import ComplexFiberBundle.Algebra.InvariantTheory.AffineGITOrbits
import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceGITTopology
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy

/-! # Affine Betti points for algebraic determinant-one matrix groups -/

noncomputable section

open Set Filter Topology
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "SL" => determinantOneMatrixUnits ι

/-- The entries of an element of a matrix subgroup. -/
def subgroupMatrixEntries (H : Subgroup Matˣ) (h : H) (i : ι × ι) : ℂ :=
  h.val.val i.1 i.2

/-- A concrete affine presentation for a determinant-one algebraic matrix group. -/
structure AffineDeterminantOneModel (H : Subgroup Matˣ) where
  det_one : H ≤ SL
  equations : Ideal (MvPolynomial (ι × ι) ℂ)
  range_eq : range (subgroupMatrixEntries (ι := ι) H) = MvPolynomial.zeroLocus ℂ equations

variable {g : ℕ}

local notation "Gen" => Fin g × Bool

/-- The affine coordinates on the surface representation space are
the entries of the images of the handle generators. -/
def subgroupSurfaceCoordinates (H : Subgroup Matˣ) (g : ℕ)
    (ρ : RepresentedSurface (A := Mat) g H) (v : Fin g × Bool × (ι × ι)) : ℂ :=
  subgroupMatrixEntries (ι := ι) H (ρ.val (v.1,v.2.1)) v.2.2

/-- The ambient group constraints can be imposed generator by
generator on determinant-one surface tuples. -/
private theorem exists_subgroupSurface_of_generator_lifts {H : Subgroup Matˣ}
    (incl : H ≤ SL) (w : RepresentedSurface (A := Mat) g SL) (u : Gen → H)
    (eq : ∀ j, (u j).val = (w.val j).val) :
    ∃ ρ : RepresentedSurface (A := Mat) g H, ρ.val = u := by
  let embedding : H →* SL := Subgroup.inclusion incl
  have equal : embedding ∘ u = w.val := funext fun j => Subtype.ext (eq j)
  have rel : Weil.handleWord u (List.finRange g) = 1 := by
    apply Subgroup.inclusion_injective incl
    change embedding (Weil.handleWord u (List.finRange g)) = embedding 1
    rw [Weil.map_handleWord,equal,map_one]
    exact w.property
  exact ⟨⟨u,rel⟩,rfl⟩

set_option maxHeartbeats 3000000 in
/-- The surface relations and the defining polynomials of the matrix
group make its surface representation space a closed affine set. -/
theorem range_subgroupSurfaceCoordinates_eq_zeroLocus {H : Subgroup Matˣ} (model : AffineDeterminantOneModel (ι := ι) H) :
    ∃ equations : Ideal (MvPolynomial (Fin g × Bool × (ι × ι)) ℂ),
      range (subgroupSurfaceCoordinates (ι := ι) H g) = MvPolynomial.zeroLocus ℂ equations := by
  classical
  let IV := Fin g × Bool × (ι × ι)
  let ambient (x : Gen → Mat) (v : IV) := x (v.1,v.2.1) v.2.2.1 v.2.2.2
  let A := matrixTupleCoordinateAlgebra (id : (Gen → Mat) → Gen → Mat)
  let gens (v : IV) : A :=
    ⟨fun x => ambient x v,Algebra.subset_adjoin (mem_range_self ((v.1,v.2.1),v.2.2))⟩
  have gen_eq : Algebra.adjoin ℂ (range fun v => (gens v).val) = A := by
    congr 1
    ext f
    constructor
    · rintro ⟨⟨i,j,k,l⟩,rfl⟩
      exact ⟨((i,j),k,l),rfl⟩
    · rintro ⟨⟨⟨i,j⟩,k,l⟩,rfl⟩
      exact ⟨(i,j,k,l),rfl⟩
  have onto : Function.Surjective (MvPolynomial.aeval (R := ℂ) gens) :=
    aeval_functionAlgebraCoordinates_surjective A gens gen_eq
  obtain ⟨sEq,hEq⟩ := exists_polynomialEquations_for_surfaceRepresentations (ι := ι) (g := g)
  choose p hp using fun k => onto (sEq k)
  have evalSurface (x : Gen → Mat) k :
      MvPolynomial.eval (ambient x) (p k) = (sEq k).val x := by
    change MvPolynomial.eval (ambient x) (p k) = functionAlgebraPoint A x (sEq k)
    rw [← hp k]
    exact (MvPolynomial.comp_aeval_apply gens (functionAlgebraPoint A x) (p k)).symm
  let bind (j : Gen) (ik : ι × ι) : IV := (j.1,j.2,ik)
  let constraints : Set (MvPolynomial IV ℂ) := range p ∪
    {q | ∃ j, ∃ r ∈ model.equations, MvPolynomial.rename (bind j) r = q}
  refine ⟨Ideal.span constraints,?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext x
  let matrices (j : Gen) : Mat := Matrix.of fun i k => x (j.1,j.2,i,k)
  have ambientEq : ambient matrices = x := rfl
  have generatorEq (j : Gen) : x ∘ bind j = fun ik => matrices j ik.1 ik.2 := rfl
  constructor
  · rintro ⟨ρ,rfl⟩
    let embedding : H →* SL := Subgroup.inclusion model.det_one
    let w : RepresentedSurface (A := Mat) g SL := ⟨embedding ∘ ρ.val, by
      change Weil.handleWord (embedding ∘ ρ.val) (List.finRange g) = 1
      rw [← Weil.map_handleWord,ρ.property,map_one]⟩
    intro q hq
    rcases hq with ⟨k,rfl⟩ | ⟨j,r,hr,rfl⟩
    · have fromSL : representedSurface_matrices w ∈ range (representedSurface_matrices (ι := ι) (g := g)) :=
        mem_range_self w
      have v := (hEq ▸ fromSL) k
      change MvPolynomial.eval (ambient (representedSurface_matrices w)) (p k) = 0
      exact (evalSurface _ k).trans v
    · rw [MvPolynomial.aeval_rename]
      have inRange := mem_range_self (f := subgroupMatrixEntries (ι := ι) H) (ρ.val j)
      have h := (model.range_eq ▸ inRange) r hr
      exact h
  · intro hx
    have detOne : matrices ∈ range (representedSurface_matrices (ι := ι) (g := g)) := by
      rw [hEq]
      intro k
      exact (evalSurface matrices k).symm.trans (hx (p k) (Or.inl (mem_range_self k)))
    obtain ⟨w,hw⟩ := detOne
    have lifts (j : Gen) : ∃ u : H, subgroupMatrixEntries (ι := ι) H u = x ∘ bind j := by
      apply mem_range.mp
      rw [model.range_eq]
      intro r hr
      rw [← MvPolynomial.aeval_rename]
      exact hx _ (Or.inr ⟨j,r,hr,rfl⟩)
    choose u hu using lifts
    have equal (j : Gen) : (u j).val = (w.val j).val := by
      apply Units.ext
      ext i k
      exact (congrFun (hu j) (i,k)).trans (congrArg (fun v => v j i k) hw).symm
    obtain ⟨ρ,hρ⟩ := exists_subgroupSurface_of_generator_lifts (ι := ι) (H := H) model.det_one w u equal
    refine ⟨ρ,?_⟩
    funext v
    rcases v with ⟨i,j,k,l⟩
    change subgroupMatrixEntries (ι := ι) H (ρ.val (i,j)) (k,l) = _
    rw [hρ]
    exact congrFun (hu (i,j)) (k,l)

/-- The Betti point over the invariant coordinate algebra of a matrix group. -/
def subgroupSurfaceBettiPoint {H : Subgroup Matˣ} (ρ : RepresentedSurface (A := Mat) g H) :
    invariantPolynomialFunctions (G := H) (subgroupSurfaceCoordinates (ι := ι) H g) →ₐ[ℂ] ℂ :=
  invariantQuotientPoint (G := H) (subgroupSurfaceCoordinates (ι := ι) H g) ρ

/-- Every complex point of the reduced Betti invariant ring is realized by
a surface representation. The reductive invariant-theory input is the
Reynolds projection for the conjugation action. -/
theorem surjective_subgroupSurfaceBettiPoint {H : Subgroup Matˣ} (model : AffineDeterminantOneModel (ι := ι) H)
    (R : ReynoldsProjection (invariantPolynomialFunctions (G := H) (subgroupSurfaceCoordinates (ι := ι) H g))) :
    Function.Surjective (subgroupSurfaceBettiPoint (ι := ι) (H := H) (g := g)) :=
  surjective_affineQuotientPoint _ (range_subgroupSurfaceCoordinates_eq_zeroLocus (g := g) model) _ R

/-- The Betti points of two Zariski-closed surface orbits agree exactly
when their surface representations are conjugate. -/
theorem subgroupSurfaceBettiPoint_eq_iff_of_closed {H : Subgroup Matˣ} (model : AffineDeterminantOneModel (ι := ι) H)
    (R : AffineReynoldsProjection (G := H) (subgroupSurfaceCoordinates (ι := ι) H g)) {ρ σ : RepresentedSurface (A := Mat) g H}
    (closedρ : IsAffineClosed (subgroupSurfaceCoordinates (ι := ι) H g) (MulAction.orbit H ρ))
    (closedσ : IsAffineClosed (subgroupSurfaceCoordinates (ι := ι) H g) (MulAction.orbit H σ)) :
    subgroupSurfaceBettiPoint (ι := ι) ρ = subgroupSurfaceBettiPoint (ι := ι) σ ↔ ρ ∈ MulAction.orbit H σ :=
  invariantQuotientPoint_eq_iff_mem_orbit_of_closed _
    (range_subgroupSurfaceCoordinates_eq_zeroLocus (g := g) model) R closedρ closedσ

set_option maxHeartbeats 2400000 in
/-- Matrix conjugation pulls the generator-entry coordinates back to
linear combinations of generator entries. -/
theorem regularAffineAction_subgroupSurfaceCoordinates {H : Subgroup Matˣ} :
    RegularAffineAction (G := H) (subgroupSurfaceCoordinates (ι := ι) H g) := by
  apply regularAffineAction_of_coordinates
  rintro a ⟨h,p,i,k⟩
  let u := subgroupSurfaceCoordinates (ι := ι) H g
  let C := polynomialFunctionAlgebra u
  let c : Mat := a.val.val
  let d : Mat := (a⁻¹).val.val
  have formula : (fun ρ => u (a • ρ) (h,p,i,k)) =
      ∑ l, ∑ m, (fun ρ => c i m * u ρ (h,p,m,l) * d l k) := by
    funext ρ
    change (c * (ρ.val (h,p)).val.val * d) i k = _
    simp only [Matrix.mul_apply,Finset.sum_apply,Finset.sum_mul]
    rfl
  rw [formula]
  have constant (s : ℂ) : (fun _ : RepresentedSurface (A := Mat) g H => s) ∈ C :=
    C.algebraMap_mem s
  exact sum_mem fun l _ => sum_mem fun m _ =>
    mul_mem (mul_mem (constant (c i m)) (polynomialCoordinate u (h,p,m,l)).property) (constant (d l k))

/-- The algebraic Betti quotient identifies exactly the surface
representations with intersecting Zariski orbit closures. -/
theorem subgroupSurfaceBettiPoint_eq_iff_orbitClosures_intersect {H : Subgroup Matˣ}
    (model : AffineDeterminantOneModel (ι := ι) H)
    (R : AffineReynoldsProjection (G := H) (subgroupSurfaceCoordinates (ι := ι) H g))
    (ρ σ : RepresentedSurface (A := Mat) g H) :
    subgroupSurfaceBettiPoint (ι := ι) ρ = subgroupSurfaceBettiPoint (ι := ι) σ ↔
      let u := subgroupSurfaceCoordinates (ι := ι) H g
      (affineClosure u (MulAction.orbit H ρ) ∩ affineClosure u (MulAction.orbit H σ)).Nonempty :=
  invariantQuotientPoint_eq_iff_affineOrbitClosures_intersect _
    (range_subgroupSurfaceCoordinates_eq_zeroLocus (g := g) model)
    (regularAffineAction_subgroupSurfaceCoordinates (ι := ι)) R ρ σ

/-- Each Betti complex point corresponds to a unique closed conjugacy
class of actual surface representations. Only orbit local closedness
and the Reynolds projection are imported from invariant theory. -/
def subgroupSurfaceClosedOrbitEquivBettiPoints {H : Subgroup Matˣ}
    (model : AffineDeterminantOneModel (ι := ι) H)
    (locallyClosed : AffineOrbitsLocallyClosed (G := H) (subgroupSurfaceCoordinates (ι := ι) H g))
    (R : AffineReynoldsProjection (G := H) (subgroupSurfaceCoordinates (ι := ι) H g)) :
    let u := subgroupSurfaceCoordinates (ι := ι) H g
    closedAffineOrbitClasses (G := H) u ≃ (invariantPolynomialFunctions (G := H) u →ₐ[ℂ] ℂ) :=
  closedAffineOrbitEquivInvariantPoints _
    (range_subgroupSurfaceCoordinates_eq_zeroLocus (g := g) model)
    (regularAffineAction_subgroupSurfaceCoordinates (ι := ι)) locallyClosed R

section AnalyticTransport

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : P} {connection : P → E}

abbrev subgroupSurfaceInvariantAlgebra (H : Subgroup Matˣ) (g : ℕ) :=
  invariantPolynomialFunctions (G := H) (subgroupSurfaceCoordinates (ι := ι) H g)

set_option maxHeartbeats 2400000 in
/-- Each regular invariant on the Betti quotient of a matrix group
is real analytic along a real-analytic family of framed monodromies. -/
theorem analyticAt_subgroupSurfaceBettiPoint_apply_of_framedTransport {H : Subgroup Matˣ}
    (family : P → RepresentedSurface (A := Mat) g H)
    (loops : Gen → List (E →L[ℝ] C(Time, Mat)))
    (analytic : AnalyticAt ℝ connection x)
    (framing : ∀ j, (fun t => ((family t).val j).val.val) =ᶠ[𝓝 x]
      fun t => pathTransport ((loops j).map fun restrict => restrict (connection t)))
    (b : subgroupSurfaceInvariantAlgebra (ι := ι) H g) :
    AnalyticAt ℝ (fun t => subgroupSurfaceBettiPoint (ι := ι) (family t) b) x := by
  let entry : Mat ≃L[ℂ] (ι → ι → ℂ) := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv.symm
  let extract (i k : ι) : Mat →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ι → ℂ) i).comp entry.toContinuousLinearMap)
  have analyticMatrix (j : Gen) : AnalyticAt ℝ (fun t => ((family t).val j).val.val) x :=
    (analyticAt_pathTransport_of_connection analytic (loops j)).congr (framing j).symm
  let V := Fin g × Bool × (ι × ι)
  let coordinates := subgroupSurfaceCoordinates (ι := ι) H g
  have analyticCoordinates (v : V) : AnalyticAt ℝ (fun t => coordinates (family t) v) x :=
    (((extract v.2.2.1 v.2.2.2).restrictScalars ℝ).analyticAt _).comp (analyticMatrix (v.1,v.2.1))
  let A := polynomialFunctionAlgebra coordinates
  let generators (v : V) : A :=
    ⟨fun u => coordinates u v,Algebra.subset_adjoin (mem_range_self v)⟩
  have onto := aeval_functionAlgebraCoordinates_surjective A generators rfl
  obtain ⟨p,hp⟩ := onto b.val
  have eval t : MvPolynomial.aeval (coordinates (family t)) p =
      subgroupSurfaceBettiPoint (ι := ι) (family t) b := by
    change MvPolynomial.aeval (coordinates (family t)) p =
      functionAlgebraPoint A (family t) b.val
    rw [← hp]
    exact (MvPolynomial.comp_aeval_apply generators (functionAlgebraPoint A (family t)) p).symm
  exact (AnalyticAt.aeval_mvPolynomial analyticCoordinates p).congr
    (Eventually.of_forall eval)

/-- For a finitely generated invariant ring the Betti points embed as
a closed affine set in finitely many complex coordinates, and framed
monodromy is real analytic in these coordinates. Finite generation is
the invariant-theory input from Hilbert's theorem. -/
theorem exists_analytic_subgroupSurfaceBettiCoordinates_of_framedTransport {H : Subgroup Matˣ}
    (finiteGeneration : Algebra.FiniteType ℂ (subgroupSurfaceInvariantAlgebra (ι := ι) H g))
    (family : P → RepresentedSurface (A := Mat) g H)
    (loops : Gen → List (E →L[ℝ] C(Time, Mat)))
    (analytic : AnalyticAt ℝ connection x)
    (framing : ∀ j, (fun t => ((family t).val j).val.val) =ᶠ[𝓝 x]
      fun t => pathTransport ((loops j).map fun restrict => restrict (connection t))) :
    let B := subgroupSurfaceInvariantAlgebra (ι := ι) H g
    ∃ (n : ℕ) (generators : Fin n → B),
      IsClosedEmbedding (fun (φ : B →ₐ[ℂ] ℂ) i => φ (generators i)) ∧
      AnalyticAt ℝ (fun t i => subgroupSurfaceBettiPoint (ι := ι) (family t) (generators i)) x := by
  obtain ⟨n,e,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp finiteGeneration
  let generators (i : Fin n) := e (MvPolynomial.X i)
  have same : MvPolynomial.aeval generators = e := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X generators i
  refine ⟨n,generators,isClosedEmbedding_complexAlgebraPointCoordinates generators (same.symm ▸ onto),?_⟩
  exact AnalyticAt.pi fun i => analyticAt_subgroupSurfaceBettiPoint_apply_of_framedTransport
    (ι := ι) (H := H) family loops analytic framing (generators i)

end AnalyticTransport

end NonlinearHodge.PaperGeometry.RelativeHolonomy