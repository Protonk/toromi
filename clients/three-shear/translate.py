#!/usr/bin/env python3
"""Emit data declarations. The theorem files are fixed and contain the independent tests."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('pair_literals', HERE.parent/'phase-pair'/'translate.py')
literals = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literals)


def rational(x):
    q = literals.rational(x)
    lean = str(q.numerator) if q.denominator == 1 else f'({q.numerator}/{q.denominator} : ℚ)'
    return lean, f'(Q2Qc (({q.numerator})#{q.denominator}))'


def vector(v):
    if len(v) != 3 or any(len(z) != 2 for z in v):
        raise ValueError('expected three rational complex coordinates')
    cs = [list(zip(*(rational(x) for x in z))) for z in v]
    lean = '⟨' + ','.join('⟨'+','.join(c[0])+'⟩' for c in cs) + '⟩'
    rocq = '(V ' + ' '.join('(C '+' '.join(c[1])+')' for c in cs) + ')'
    return lean, rocq


def table(rows):
    literals.read_rows(rows, False)
    lean, rocq = [], []
    for k, *v in rows:
        lv, rv = vector(v)
        lean.append('⟨⟨'+','.join(map(str,k))+'⟩,'+lv+'⟩')
        rocq.append('M (K '+' '.join(f'({n})' for n in k)+') '+rv)
    return lean, rocq


def emit(doc, directory, module='ShearData', fault=None):
    lean = ['import Toromi.ThreeShear','namespace Toromi.'+module,'set_option maxRecDepth 16384']
    rocq = ['From Stdlib Require Import List ZArith QArith Qcanon.',
            'From Toromi Require Import Fourier ThreeShear.', 'Import ListNotations.']
    def definition(name, typ, values):
        lean.append(f'def {name} : {typ[0]} := {values[0]}')
        rocq.append(f'Definition {name} : {typ[1]} := {values[1]}.')
    def poly(name, rows):
        l, r = table(rows)
        pieces = []
        for i in range(0,len(rows),24):
            part = name+'Part'+str(i//24)
            definition(part, ('Poly','poly'),
                       ('[\n'+',\n'.join(l[i:i+24])+']','[\n'+';\n'.join(r[i:i+24])+']'))
            pieces.append(part)
        definition(name,('Poly','poly'),tuple([' ++ '.join(pieces) or '[]']*2))
    expected = {'format','control','doubled','residual','gradient_sums','residual_sums',
                'initial_weighted_sum','g','r','Tloc','tau','cubic_error_factor','receiver_lower_factor'}
    if set(doc) != expected or doc['format'] != 'toromi.three-shear.v1':
        raise ValueError('invalid interval certificate')
    for label, m in [('control',1),('doubled',2)]:
        d = doc[label]
        fields = ('input','j1','j2')
        vectors = ('raw_left','raw_right','raw','derivative','quadratic','cosine_quadratic')
        if set(d) != {'m',*fields,*vectors} or type(d['m']) is not int or d['m'] != m:
            raise ValueError('invalid shear datum')
        for f in fields:
            poly(label+'_'+f, d[f])
        for f in vectors:
            definition(label+'_'+f, ('Vec','vec'),vector(d[f]))
    if len(doc['residual']) != 5 or len(doc['gradient_sums']) != 3 or len(doc['residual_sums']) != 5:
        raise ValueError('incorrect number of time degrees')
    for i, rows in enumerate(doc['residual']):
        poly('rho'+str(i),rows)
    for f in ['gradient_sums','residual_sums']:
        pairs=[rational(x) for x in doc[f]]
        definition(f,('List ℚ','list Qc'),('['+','.join(x for x,_ in pairs)+']',
                                              '['+';'.join(y for _,y in pairs)+']'))
    for f in ('initial_weighted_sum','g','r','Tloc','tau','cubic_error_factor','receiver_lower_factor'):
        definition(f,('ℚ','Qc'),rational(doc[f]))
    if fault is not None:
        definition('fault',('Nat','nat'),(str(fault),str(fault)+'%nat'))
    lean.append('end Toromi.'+module)
    directory.mkdir(exist_ok=True,parents=True)
    for ext, lines in [('lean',lean),('v',rocq)]:
        (directory/(module+'.'+ext)).write_text('\n\n'.join(lines)+'\n')


def corrupt(doc, name, faults):
    sys.path.insert(0,str(HERE.parents[1]/'experiments'/'three-shear'))
    from reproduce import rows
    from fourier import C, advection, combine, laplacian
    def decode(table):
        return {tuple(k): tuple(C(literals.rational(z[0]),literals.rational(z[1])) for z in v)
                for k,*v in table}
    d = doc['doubled']
    op = faults[name]
    if op['operation'] in ('unproject-both-outer-products','omit-B(a,d)'):
        a, j = decode(d['input']), decode(d['j1'])
        if op['operation'] == 'unproject-both-outer-products':
            wrong = combine(laplacian(j), advection(j,a,False), advection(a,j,False))
        else:
            wrong = combine(laplacian(j), advection(j,a))
        d['j2'] = rows(wrong)
    elif op['operation'] == 'use-J2-as-quadratic':
        d['quadratic'] = d['derivative']
    elif op['operation'] == 'remove-residual-pair':
        k = op['key']
        layer = doc['residual'][op['degree']]
        layer[:] = [row for row in layer if row[0] not in (k,[-z for z in k])]
    elif op['operation'] == 'raise-valid-residual-bound':
        doc['r'] = op['r']
        doc['cubic_error_factor'] = str(2*literals.rational(op['r'])/3)
    else:
        raise ValueError('unknown corruption operation')


if __name__ == '__main__':
    faults = json.loads((HERE.parents[1]/'experiments/three-shear/corruptions.json').read_text())
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('certificate',type=Path)
    ap.add_argument('directory',type=Path)
    ap.add_argument('--corrupt',choices=list(faults))
    args=ap.parse_args()
    doc=json.loads(args.certificate.read_text(),object_pairs_hook=literals.unique_members)
    if args.corrupt:
        corrupt(doc,args.corrupt,faults)
        emit(doc,args.directory,fault=list(faults).index(args.corrupt))
    else:
        emit(doc,args.directory)
