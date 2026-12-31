#!/bin/sh
# Rebuild coef.h (exact linear algebra), dop.h (DOP853 tableau from scipy), compile, follow one spiral by bisection (~30 s)
set -e
cd "$(dirname "$0")"; python3 jet.py
python3 -c "
from scipy.integrate._ivp import dop853_coefficients as d
A=d.A[:12,:12]
open('dop.h','w').write('static const double DA[12][12]={%s};static const double DB[12]={%s};'%(','.join('{'+','.join(repr(float(v)) for v in r)+'}' for r in A),','.join(repr(float(v)) for v in d.B)))"
gcc -O3 -ffast-math -DITS=16 spiral.c -o spiral -lm
./spiral 4 16 0.05 0.03 0.02 -0.03 0.3 || true
