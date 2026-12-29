# Appendix E source attribution

The following files adapt parts of [SharpContractionCutJohnEllipsoid](https://github.com/DrZhouKarl/SharpContractionCutJohnEllipsoid/tree/c680a017310bdb7a19bc8e087145d4658f1b980f/SharpCut) at commit `c680a017310bdb7a19bc8e087145d4658f1b980f`.

| Module under Khachiyan | Source modules under SharpCut |
| --- | --- |
| ContactFrame | JohnFrame, Optimization/Certificate |
| JohnPerturbation | MatrixTools, John/PolarBody, John/UniformBarrier, John/MatrixPerturbation, John/FeasiblePerturbation |
| JohnNecessity | John/CompactConvexHull, John/ContactMoments, John/Necessity |
| ContactMatrix | Determinant/SchurGeometry (inverse Cauchy inequality) |

These selections use the local Euclidean definitions in the `Khachiyan.Contact` namespace. The contact argument does not depend on the sharp central-cut bound. No dependency on a second copy of Khachiyan is required.

```text
MIT License

Copyright (c) 2026 Zhou Longfei

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
