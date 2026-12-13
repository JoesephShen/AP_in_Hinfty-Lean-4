# Manuscript correspondence

* Spaces and Approximation define bounded holomorphic functions on the open disc and continuous functions on the closed disc holomorphic in its interior. Rank at most n is a sum of n rank-one maps. AP uses compact sets. UAP uses tuples of n vectors, a common operator bound and a rank bound depending on n.
* Nuclear, TraceRealization and TraceBound give the series comparison, independence, symmetry, nuclear estimate, cocycle identity and concrete_trace_criterion. The symbol kernel is the compact ideal by TaylorModel.kernel. For the trivial scalar actions, traceExact asks for a continuous primitive on the nuclear operators vanishing on that kernel. The sign of a primitive can be absorbed into the primitive. The general Selivanov theorem is historical background.
* Model and Exactness give compact compressions, AP of the kernel, the split equivalence and lemma_one. The two distances are expressed by bounds for every candidate implementer and arbitrarily small slack. A nonzero kernel of the map on first cohomology is expressed by a continuous derivation that has an ambient implementer but no boundary implementer.
* Windows, Blend, Jets and Assembly give the rational windows, localized gluing, finite jets and probes. A chord-distance choice of peak replaces the angular formula. Vitali handles holomorphic sums. The modulated Fejér mean is used through its finite band and majorization. The code defines m(k) = d(k) D(k). Blocks.core proves weak nullity using the shrinking adjoints and the vanishing of the initial projections.
* Traversal, Labels, Kernels, Past, Cylinders, Polygon, Arc, Halfspace and Order implement postorder via nested real intervals, finite-field labels with at most four collisions, past histories and support rules. Positive, Correction and the level estimates control the quotient differences. UniformProduct, UniformQuotient and QuotientSlices construct the uniform tensor closures, quotient, slices and mean. tree_class proves norm one, ordinary convergence of the diagonal integrals to one and membership of every row in the uniform closure of the eventual strict cone. The manuscript calls that closure Z. In the code C.Z denotes the subspace before closure. Taking the uniform closure of the tensor span absorbs this distinction.
* Digits, Haar and Curve prove separation on the frequency box, the diagonal limit, the polynomial coefficient identity and the gap. Reduction builds Pairings, SourceTensor and Spectrum. Slices and Polynomials assemble the lifted maps. Conclusion.build_witness chooses the degrees, forms the orbit and constructs an ambient cycle of distance one. unit_cycle discharges the model and source parameters. Lemma 1 implies no_ap. The disc algebra appears only in the corollary on this route. Earlier bundled reduction statements remain available for comparison.

## Reference audit

The former inputs liu_shen_ranks, circle_fejer and product_tori have been removed from the axiom list. The latter two names now denote theorems. regular_arcs is also proved.

### Calkin model

* liu_shen is the split realization used in Model.lean. liu_shen_blocks records the realization together with its core copies in Jets.lean. See R. Liu and J. Shen, Inverse-limit detection envelopes as Calkin algebras, Theorem 1.1, Lemmas 6.2 and 6.3, equation (6.4), Theorem 6.7 (G1), (G2), (G4), (G6), Lemma 7.9 and Corollary 10.30(i).
* TaylorDual represents the dual of the quotient by zⁿH∞ as the annihilator of that ideal, using standard isometric quotient duality (e.g. Megginson, An Introduction to Banach Space Theory, Chapter 1). The integer n is r+1. The input uses cofinal occurrence of rank-supported isometric copies with the dual right multiplication action. It includes compatibility of the symbol, approximants and copies on the same space. The shrinking initial projections are expressed by convergence on vectors and dual vectors. This identification with the source model is external.
* asHardy and dual_sup prove the unit-ball supremum formula. restrictJet constructs continuous dual functionals from bounded weights and proves the annihilation property. block_orbit proves the norm and multiplier statements. jet_norm and Blocks.core give weakly null unit vectors. No orbit supremum formula or weight-space embedding is in liu_shen_blocks.

### Circle analysis

* circle_haar is normalized Haar orthogonality for two circle characters with norm-one extension. See Grafakos, Classical Fourier Analysis, §3.1. The extension to bounded functions is Hahn–Banach. Extension beyond the bounded subspace is algebraic. Estimates apply only under the displayed bounds.
* fejer_integrals packages the positive normalized Fejér integrals. See Grafakos, Example 1.2.18, Definition 3.1.8 and Proposition 3.1.10 for the kernels, their frequencies and approximate identity property. For the cauchy field, multiplication of a degree-n trigonometric polynomial by the jth character with j>n leaves only positive powers. Integration against the radial restriction of a holomorphic function gives zero by Cauchy's integral theorem (Ahlfors, Complex Analysis, Chapter 4). The radial field follows by bounded convergence (Folland, Real Analysis, Chapter 2). The bound dom requires a continuous majorant. It imposes no positivity condition on algebraic extensions to unbounded functions.
* The radii 1−2⁻ᵏ, modulation by a negative character, monomial identity, high-degree annihilation, passage to a norm-one limit, majorant estimate and construction of the Jet are in Radial.lean and Jets.lean. The theorem circle_fejer uses only fejer_integrals and extend_limit.

### Product Fourier analysis

finite_fejer has no Sample, tree, quotient or Hardy space parameter. For any finite coordinate set S it imports a simultaneous version of the following facts. See FejerBox in FourierInput.lean.

| Fields | Interpretation and reference |
|---|---|
| dim, grid, size, digit, freq, sorted | Enumerate S by decreasing priority, breaking ties arbitrarily. Encode characters by lists of that length, with zero padding of the coefficient functions off this set of lists. The grid consists of the degree-a rectangular box. The first nonzero digit has the largest active priority. This finite indexing convention is part of the interface. |
| coeff, mirror, integral, bound, mass, shortCoeff | Normalized Haar integral, Fourier coefficient at i and at −i, and the integral norm inequality. Grafakos §3.1 and Folland Chapter 2. |
| coordinate | Integration in one independent variable gives character orthogonality by Fubini, Folland Chapter 2 and Grafakos §3.1. Only a single variable and a monomial are involved. |
| plancherel | Ordinary bilinear Parseval formula with absolute convergence by Cauchy–Schwarz. Grafakos Proposition 3.2.7. The use of −i on the second factor removes conjugation. |
| weight, cap, approx, outside, conv, contraction, expansion, reverse | Product Fejér kernel, with factors max(0,1−abs(iⱼ)/(a+1)). Grafakos Definition 3.1.8 and Proposition 3.1.10. Coefficients outside the frequency lattice vanish by convention, and dummy weights there can be one. The second expansion reindexes the symmetric box. The contraction is integration against a probability kernel. The point sequence supplies arbitrary circle coordinates. |

The choice of extensions to arbitrary functions follows the same Hahn–Banach convention as for circle_haar. The two expansions and Parseval identity are used on bounded measurable cylinder functions only. The imported claims include the indexing conventions. Their simultaneous realization as a Lean structure remains external.

The following steps are proved in Lean.

1. Polygon constructs equal-angle centers, proves the chord bound and selects a measurable covering cell, allowing overlaps. Arc verifies the rate and stability under products. Cylinders constructs bounded, componentwise measurable functions with prescribed coordinate dependence and proves uniform closure and pasting.
2. FourierInput.series_limit proves dominated convergence for the absolutely summable coefficient products. FejerBox.parseval derives the doubly weighted diagonal limit. shift_sign derives the ordered support property by applying single-coordinate orthogonality at the distinguished coordinate and at every coordinate of at least its priority.
3. Halfspace constructs the cones and the filtered algebra. Integrate constructs iterated averaging of kernels and proves its norm bound, evaluates characters on the curve, and derives the entire double sum by integrating two finite expansions. Haar.assembled and product_tori supply the source model using only finite_fejer and circle_haar.
4. Digits and Curve implement the specific base 4a+1, the separation argument, the degree shift and the coefficient computation.

### Other textbook and literature inputs

| Declaration | Source and formulation |
|---|---|
| binary_field | Dummit and Foote, Abstract Algebra, §14.3, finite fields of prime power order. Only p=2 is needed. |
| compact_adjoint, compact_weak | Conway, A Course in Functional Analysis, chapters on Banach spaces and compact operators. Schauder's theorem, adjoint norm identity and norm convergence on weakly null sequences. |
| norming_pair, distance_dual, uniform_separation | Hahn–Banach and its distance formula, e.g. Conway, A Course in Functional Analysis, Chapter III. The factor two allows slack without a best approximant. |
| extend_limit | Hahn–Banach applied to the norm-one ordinary limit on convergent sequences inside bounded sequences. Algebraic extension to the ambient vector space uses basis extension. |
| uniform_quotient | Banach quotient theorem and quotient universal property, e.g. Megginson Chapter 1. The formulation uses the supremum norm, representatives with positive slack and descent of linear functionals. |
| tensor_range, injective_compact | Ryan, Introduction to Tensor Products of Banach Spaces, Chapter 3 on injective tensors and approximable maps. Finite-rank maps have totally bounded images on the unit ball, uniform limits preserve total boundedness, and completeness gives relatively compact range. The second declaration includes completeness of H∞ by the locally uniform limit theorem. |
| vitali_series, poly_max | Classical Vitali convergence and maximum modulus theorems, e.g. Conway, Functions of One Complex Variable I, chapters on elementary properties and compactness. The series formulation uses absolute convergence and a uniform bound on the partial sums. |
| grothendieck_trace | Grothendieck, Produits tensoriels topologiques et espaces nucléaires (1955), trace criterion. See also Ryan, Chapter 4 on the approximation property. The input expresses the trace in terms of nuclear expansions. |
| discUAP_bid | Lindenstrauss, Some open problems in Banach space theory, remark after Question 8. Only the implication to the bidual is used. https://www.numdam.org/item/SC_1975-1976__15__A6_0.pdf |
| discSplit | González and Kania, Grothendieck spaces: the landscape and perspectives, argument in Example 4.4.2, https://arxiv.org/pdf/2102.03838. Only a bounded left inverse is used from the displayed direct sum. |

The references to standard books identify the results used. They do not claim a verbatim match of Lean declarations with the printed statements.
