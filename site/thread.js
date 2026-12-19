// Toromi, Figure 1. The time integral is analytic. Only the image is sampled.
(() => {
  "use strict";
  const canvas = document.querySelector("canvas");
  const context = canvas.getContext("2d");
  if (!context) return;

  const { PI, cos, sin, exp, expm1, min, max, hypot, abs, floor } = Math;
  const exposures = 384, intervals = 384;
  const shutter = 17 / 25;
  const points = exposures * (intervals + 1);
  const thread = new Float64Array(3 * points);
  const projected = new Float64Array(2 * points);

  // One period of (0, 0, h). Centre the displayed lift on h = 1.03.
  // Each point stays at its original height. Integrate the two heat modes
  // there, with decay rates 1 and 4. No step feeds its rounding into the next.
  for (let i = 0; i <= intervals; i++) {
    const z = (2 * i / intervals - 1) * PI;
    const h = z + 1.03;
    const x1 = sin(h), y1 = cos(h);
    const x2 = sin(2 * h + 0.7), y2 = cos(2 * h + 0.7);
    for (let j = 0; j < exposures; j++) {
      const t = shutter * j / (exposures - 1);
      const a = -(27 / 20) * expm1(-t);
      const b = -(9 / 20) * expm1(-4 * t);
      const k = 3 * (j * (intervals + 1) + i);
      thread[k] = a * x1 + b * x2;
      thread[k + 1] = a * y1 + b * y2;
      thread[k + 2] = z;
    }
  }

  // Convert accumulated ink to blue, cyan and white only after projection.
  const rgba = new Uint8ClampedArray(4096 * 4);
  for (let i = 1; i < 4096; i++) {
    const d = i / 285, alpha = 1 - exp(-1.22 * d);
    rgba[4 * i] = 255 * (1 - exp(-0.19 * d)) / alpha;
    rgba[4 * i + 1] = 255 * (1 - exp(-0.74 * d)) / alpha;
    rgba[4 * i + 2] = 255;
    rgba[4 * i + 3] = 255 * alpha;
  }
  const palette = new Uint32Array(rgba.buffer);
  const home = [-0.4, 1.32, -0.42, 1, 0, 0];
  let [az, tilt, roll, zoom, panX, panY] = home;
  let ink, image, pixels, frame;

  function paint() {
    frame = null;
    const box = canvas.parentElement.getBoundingClientRect();
    if (!box.width || !box.height) return;
    const dpr = min(2.5, 1600 / box.width, 2000 / box.height, max(1.75, devicePixelRatio));
    const w = Math.round(box.width * dpr), h = Math.round(box.height * dpr);
    if (!image || canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
      ink = new Float32Array(w * h);
      image = context.createImageData(w, h);
      pixels = new Uint32Array(image.data.buffer);
    } else ink.fill(0);

    const c = cos(az), s = sin(az), cp = cos(tilt), sp = sin(tilt), cr = cos(roll), sr = sin(roll);
    let left = Infinity, top = Infinity, right = -Infinity, bottom = -Infinity;
    for (let i = 0, j = 0; i < thread.length; i += 3) {
      const x = thread[i], y = thread[i + 1], z = thread[i + 2];
      const a = c * x + s * y, k = -s * x + c * y;
      const m = sp * k + cp * z, f = 6 / (6 + cp * k - sp * z);
      const X = (cr * a - sr * m) * f, Y = -(sr * a + cr * m) * f;
      projected[j++] = X;
      projected[j++] = Y;
      left = min(left, X); right = max(right, X);
      top = min(top, Y); bottom = max(bottom, Y);
    }
    const scale = 0.89 * zoom * min(w / (right - left), h / (bottom - top));
    const ox = w * (0.5 + panX) - scale * (left + right) / 2;
    const oy = h * (0.5 + panY) - scale * (top + bottom) / 2;

    // Every original interval receives the same dose even when foreshortened.
    // Subdivide in screen space and share each sample between four pixels.
    const dose = 0.42 * scale * 2 * PI / intervals;
    for (let j = 0, p = 0; j < exposures; j++) {
      let x = ox + projected[p++] * scale, y = oy + projected[p++] * scale;
      for (let k = 0; k < intervals; k++) {
        const x1 = ox + projected[p++] * scale, y1 = oy + projected[p++] * scale;
        if (max(x, x1) >= 0 && min(x, x1) < w && max(y, y1) >= 0 && min(y, y1) < h) {
          const dx = x1 - x, dy = y1 - y;
          const n = 1 + floor(1.45 * max(abs(dx), abs(dy))), weight = dose / n;
          for (let i = 0; i < n; i++) {
            const u = (i + 0.5) / n, X = x + u * dx, Y = y + u * dy;
            if (X < 0 || X >= w - 1 || Y < 0 || Y >= h - 1) continue;
            const a = floor(X), b = floor(Y), q = a + b * w, fx = X - a, fy = Y - b;
            ink[q] += weight * (1 - fx) * (1 - fy);
            ink[q + 1] += weight * fx * (1 - fy);
            ink[q + w] += weight * (1 - fx) * fy;
            ink[q + w + 1] += weight * fx * fy;
          }
        }
        x = x1; y = y1;
      }
    }
    for (let i = 0; i < ink.length; i++) pixels[i] = palette[min(4095, floor(ink[i] * 285))];
    context.putImageData(image, 0, 0);
    canvas.hidden = false;
  }

  function queue() {
    if (!frame) frame = requestAnimationFrame(paint);
  }
  function reset() {
    [az, tilt, roll, zoom, panX, panY] = home;
    queue();
  }

  const full = document.querySelector("#full");
  const clamp = (v, lo, hi) => min(hi, max(lo, v));
  function point(x, y) {
    const box = canvas.parentElement.getBoundingClientRect();
    return [(x - box.left) / box.width - 0.5, (y - box.top) / box.height - 0.5];
  }
  function move(factor, from = [0, 0], to = from) {
    const next = clamp(zoom * factor, 0.35, 16);
    const bound = 0.45 * next;
    panX = clamp(to[0] + (panX - from[0]) * next / zoom, -bound, bound);
    panY = clamp(to[1] + (panY - from[1]) * next / zoom, -bound, bound);
    zoom = next;
  }

  const contacts = new Map();
  let tap, lastTap;
  function pair() {
    const [a, b] = contacts.values(), dx = b.x - a.x, dy = b.y - a.y;
    return { mid: point(a.x + dx / 2, a.y + dy / 2), span: max(6, hypot(dx, dy)), angle: Math.atan2(-dy, dx) };
  }
  canvas.addEventListener("pointerdown", e => {
    if (e.button !== 0 || contacts.size === 2) return;
    canvas.setPointerCapture(e.pointerId);
    contacts.set(e.pointerId, { x: e.clientX, y: e.clientY });
    tap = contacts.size === 1 ? e : null;
    if (!tap) lastTap = null;
  });
  canvas.addEventListener("pointermove", e => {
    const prior = contacts.get(e.pointerId);
    if (!prior) return;
    const x = e.clientX, y = e.clientY;
    if (tap && hypot(x - tap.clientX, y - tap.clientY) > 5) tap = null;
    const first = contacts.size === 2 ? pair() : null;
    contacts.set(e.pointerId, { x, y });
    if (first) {
      const second = pair();
      move(second.span / first.span, first.mid, second.mid);
      roll += second.angle - first.angle;
    } else if (e.shiftKey) {
      move(1, point(prior.x, prior.y), point(x, y));
    } else {
      const speed = PI / (canvas.clientWidth * max(1, zoom));
      az += (x - prior.x) * speed;
      tilt += (y - prior.y) * speed;
    }
    queue();
  });
  function release(e) {
    if (!contacts.delete(e.pointerId)) return;
    if (tap && e.type === "pointerup" && e.timeStamp - tap.timeStamp < 320) {
      if (lastTap && e.timeStamp - lastTap.timeStamp < 350 &&
          hypot(e.clientX - lastTap.clientX, e.clientY - lastTap.clientY) < 24) {
        lastTap = null;
        reset();
      } else lastTap = e;
    } else lastTap = null;
    tap = null;
  }
  for (const type of ["pointerup", "pointercancel", "lostpointercapture"]) canvas.addEventListener(type, release);

  // Allow ordinary wheel scrolling past the figure until the reader selects it.
  canvas.addEventListener("wheel", e => {
    if (full && !e.ctrlKey && document.activeElement !== canvas) return;
    e.preventDefault();
    const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? canvas.clientHeight : 1;
    move(exp(clamp(-e.deltaY * unit * (e.ctrlKey ? 0.01 : 0.002), -0.65, 0.65)), point(e.clientX, e.clientY));
    queue();
  }, { passive: false });

  let pinch = 1;
  canvas.addEventListener("gesturestart", e => { e.preventDefault(); pinch = e.scale; });
  canvas.addEventListener("gesturechange", e => {
    e.preventDefault();
    if (!contacts.size && pinch && e.scale > 0) {
      move(e.scale / pinch, Number.isFinite(e.clientX) ? point(e.clientX, e.clientY) : [0, 0]);
      queue();
    }
    pinch = e.scale;
  });

  canvas.addEventListener("keydown", e => {
    if (e.metaKey || e.altKey || e.ctrlKey) return;
    const step = (e.shiftKey ? 0.02 : 0.1) / max(1, zoom);
    switch (e.key) {
      case "ArrowLeft": az -= step; break;
      case "ArrowRight": az += step; break;
      case "ArrowUp": tilt -= step; break;
      case "ArrowDown": tilt += step; break;
      case "+": case "=": move(1.18); break;
      case "-": move(1 / 1.18); break;
      case "0": case "Home": reset(); break;
      case "Escape": canvas.blur(); return;
      default: return;
    }
    e.preventDefault();
    queue();
  });

  // Pass the current view to the standalone plate without cookies or storage.
  if (full) {
    full.addEventListener("click", () => {
      const view = [az, tilt, roll, zoom, panX, panY];
      full.hash = view.every((v, i) => v === home[i]) ? "" : view.map(v => v.toFixed(6)).join(",");
    });
  } else {
    const v = location.hash.slice(1).split(",").map(Number);
    if (v.length === 6 && v.every(Number.isFinite) && v[3] >= 0.35 && v[3] <= 16 &&
        abs(v[4]) <= 0.45 * v[3] && abs(v[5]) <= 0.45 * v[3]) {
      [az, tilt, roll, zoom, panX, panY] = v;
    }
  }
  new ResizeObserver(queue).observe(canvas.parentElement);
  queue();
})();
