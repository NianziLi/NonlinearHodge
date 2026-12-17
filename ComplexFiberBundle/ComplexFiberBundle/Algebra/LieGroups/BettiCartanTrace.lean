import ComplexFiberBundle.Algebra.LieGroups.BettiCartanInvolution
import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTraceInvariantGerms
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSignReconstruction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.Matrix

/-! # Cartan conjugation in determinant-one trace charts -/

noncomputable section

open Filter
open scoped Matrix Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local instance traceMatrixContinuousStar : @ContinuousStar Mat
    (inferInstance : PseudoMetricSpace Mat).toUniformSpace.toTopologicalSpace
    (inferInstance : StarMul Mat).toStar :=
  ⟨(continuous_id : Continuous (id : Mat → Mat)).matrix_conjTranspose⟩
local notation "H" => determinantOneMatrixUnits ι
local notation "Gen" => Fin g × Bool
local notation "Rep" => RepresentedSurface g H

/-- The adjoint preserves determinant one. -/
theorem determinantOneMatrixUnits_star_closed (u : Matˣ) (hu : u ∈ H) :
    star u ∈ H := by
  have h := congrArg Units.val (show Units.map Matrix.detMonoidHom u = 1 from hu)
  change Matrix.det (u : Mat) = 1 at h
  change Units.map Matrix.detMonoidHom (star u) = 1
  apply Units.ext
  change Matrix.det ((u : Mat)ᴴ) = 1
  rw [Matrix.det_conjTranspose,h,star_one]

/-- An invariant subspace for an invertible matrix is invariant under its
inverse, by surjectivity of the restriction in finite dimension. -/
private theorem inv_mulVec_mem {S : Submodule ℂ (ι → ℂ)} (u : Matˣ)
    (stable : ∀ v ∈ S, (u : Mat).mulVec v ∈ S) :
    ∀ v ∈ S, (↑u⁻¹ : Mat).mulVec v ∈ S := by
  let t : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := Matrix.toLin'OfInv u.inv_mul u.mul_inv
  let r : S →ₗ[ℂ] S := t.toLinearMap.restrict stable
  have hinj : Function.Injective r := by
    intro v w h
    exact Subtype.ext (t.injective (congrArg Subtype.val h))
  intro v hv
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hinj ⟨v,hv⟩
  have eq : t w.val = v := congrArg Subtype.val hw
  have he : t.symm v = w.val := (t.symm_apply_eq).mpr eq.symm
  change t.symm v ∈ S
  rw [he]
  exact w.property

/-- An invariant subspace for the inverse-adjoint tuple has an orthogonal
complement invariant under the original tuple. -/
theorem irreducible_adjointCartan_tuple {J : Type*} (u : J → Matˣ)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → (u j : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → (↑(star (u j))⁻¹ : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro S invariant
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let T : Submodule ℂ (EuclideanSpace ℂ ι) := S.comap e.toLinearMap
  let U : Submodule ℂ (ι → ℂ) := Tᗮ.comap e.symm.toLinearMap
  have starInvariant (j : J) (v : ι → ℂ) (hv : v ∈ S) :
      ((u j : Mat)ᴴ).mulVec v ∈ S := by
    simpa only [inv_inv,Units.coe_star] using! inv_mulVec_mem (star (u j))⁻¹ (invariant j) v hv
  have Uinv (j : J) (v : ι → ℂ) (hv : v ∈ U) : (u j : Mat).mulVec v ∈ U := by
    change e.symm v ∈ Tᗮ at hv
    change e.symm ((u j : Mat).mulVec v) ∈ Tᗮ
    have step : e.symm ((u j : Mat).mulVec v) = Matrix.toEuclideanLin (u j : Mat) (e.symm v) := rfl
    rw [step,Submodule.mem_orthogonal]
    intro w hw
    rw [← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    apply Submodule.inner_right_of_mem_orthogonal _ hv
    change e (Matrix.toEuclideanLin ((u j : Mat)ᴴ) w) ∈ S
    exact starInvariant j (e w) hw
  have hT : U.map e.symm.toLinearMap = Tᗮ :=
    Submodule.map_comap_eq_of_surjective e.symm.surjective _
  have hS : T.map e.toLinearMap = S :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  rcases irreducible U Uinv with h | h
  · rw [h,Submodule.map_bot] at hT
    have eq : T = ⊤ := by rw [← T.orthogonal_orthogonal,← hT,Submodule.bot_orthogonal_eq_top]
    right
    rw [← hS,eq,Submodule.map_top,LinearMap.range_eq_top]
    exact e.surjective
  · have top : LinearMap.range e.symm.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr e.symm.surjective
    rw [h,Submodule.map_top,top] at hT
    have eq : T = ⊥ := by rw [← T.orthogonal_orthogonal,← hT,Submodule.top_orthogonal_eq_bot]
    exact Or.inl (hS.symm.trans (by rw [eq,Submodule.map_bot]))

local notation "Orbit" => MulAction.orbitRel.Quotient H Rep
local notation "Irred" => irreducibleRepresentedSurfaceOrbits (ι := ι) g
variable (ι g) in
/-- Cartan conjugation on the determinant-one surface orbit space. -/
def determinantOneOrbitCartan :
    Orbit ≃ₜ Orbit :=
  representedSurfaceAdjointCartan determinantOneMatrixUnits_star_closed

local notation "cartan" => determinantOneOrbitCartan ι g

/-- Cartan conjugation preserves the irreducible locus of the actual
determinant-one surface quotient. -/
theorem adjointCartan_mem_irreducibleOrbit {q : Orbit} (hq : q ∈ Irred) :
    cartan q ∈ Irred := by
  obtain ⟨x,rfl,irreducible⟩ := hq
  exact ⟨representedSurfacePostcomp (adjointCartan determinantOneMatrixUnits_star_closed) x,
    rfl,irreducible_adjointCartan_tuple (fun j => (x.val j).val) irreducible⟩

/-- Restrict the Cartan involution to the irreducible locus. -/
def adjointCartanIrreducibleOrbit : Irred ≃ₜ Irred := by
  let f : Irred → Irred := fun q => ⟨cartan q.val,adjointCartan_mem_irreducibleOrbit q.property⟩
  have inv : Function.Involutive f := by
    intro q
    apply Subtype.ext
    change cartan (cartan q.val) = q.val
    exact representedSurfaceOrbitInvolution_involutive _
      (adjointCartan_involutive determinantOneMatrixUnits_star_closed)
      (continuous_adjointCartan determinantOneMatrixUnits_star_closed) q.val
  have cont : Continuous f := ((cartan : Orbit ≃ₜ Orbit).continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨f,f,inv,inv⟩,cont,cont⟩

private theorem coe_unitWord (u : Gen → Matˣ) (w : FreeMonoid Gen) :
    (↑(FreeMonoid.lift u w) : Mat) = matrixWordValue (fun j => (u j : Mat)) w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp only [map_one,Units.val_one]
  | of j => simp only [matrixWordValue,FreeMonoid.lift_eval_of]
  | mul p q hp hq => simp only [map_mul,Units.val_mul,hp,hq]

/-- Conjugating a trace after applying Cartan gives the trace of the
inverse of the original word. -/
theorem star_traceWord_adjointCartan (x : Rep) (w : FreeMonoid Gen) :
    star (representedSurface_traceWord H w
      (representedSurfaceAdjointCartan determinantOneMatrixUnits_star_closed (HitchinSlice.orbitMk x))) =
      Matrix.trace ((matrixWordValue (representedSurface_matrices x) w)⁻¹) := by
  let y := representedSurfacePostcomp (adjointCartan determinantOneMatrixUnits_star_closed) x
  change star (representedSurface_traceWord H w (HitchinSlice.orbitMk y)) = _
  rw [representedSurface_traceWord_orbitMk]
  change star (Matrix.trace (matrixWordValue (representedSurface_matrices y) w)) = _
  let wordX : FreeMonoid Gen →* Matˣ := FreeMonoid.lift fun j => (x.val j).val
  let wordY : FreeMonoid Gen →* Matˣ := FreeMonoid.lift fun j => (y.val j).val
  have valueX : (↑(wordX w) : Mat) = matrixWordValue (representedSurface_matrices x) w :=
    coe_unitWord (fun j => (x.val j).val) w
  have valueY : (↑(wordY w) : Mat) = matrixWordValue (representedSurface_matrices y) w :=
    coe_unitWord (fun j => (y.val j).val) w
  have relation : wordY w = (star (wordX w))⁻¹ := by
    clear valueX valueY
    induction w using FreeMonoid.inductionOn with
    | one => simp only [map_one,star_one,inv_one]
    | of j => simp only [wordX,wordY,FreeMonoid.lift_eval_of]; rfl
    | mul p q hp hq => simp only [map_mul,hp,hq,star_mul,mul_inv_rev]
  rw [← valueY,← valueX,relation,Units.coe_star_inv,
    Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]
  change star (Matrix.trace ((↑(wordX w)⁻¹ : Mat)ᴴ)) = _
  rw [Matrix.trace_conjTranspose,star_star]

/-- The conjugated trace of the Cartan-transformed orbit has a
holomorphic extension in each finite trace chart. -/
theorem SurfaceTraceChart.exists_analytic_starTrace_adjointCartan
    (C : SurfaceTraceChart ι g) (x : Rep) (w : FreeMonoid Gen)
    (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source) :
    ∃ F, AnalyticAt ℂ F
        (representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) x)) ∧
      (fun q => star (representedSurface_traceWord H w
        (representedSurfaceAdjointCartan determinantOneMatrixUnits_star_closed q))) =ᶠ[
          𝓝 (HitchinSlice.orbitMk (G := H) x)]
        F ∘ representedSurface_traceTable C.word := by
  apply (C.exists_analytic_traceExtension_iff_representationExtension_at_orbit _ x hx).2
  let a := representedSurface_matrices x
  refine ⟨fun u => Matrix.trace ((matrixWordValue u w)⁻¹),?_, Eventually.of_forall ?_⟩
  · have word (p : FreeMonoid Gen) :
        AnalyticAt ℂ (fun u : Gen → Mat => matrixWordValue u p) a := by
      induction p using FreeMonoid.inductionOn with
      | one => simpa only [map_one] using (analyticAt_const (v := (1 : Mat)) (x := a))
      | of j =>
        simpa only [matrixWordValue,FreeMonoid.lift_eval_of] using!
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Gen => Mat) j).analyticAt a
      | mul p q hp hq => simpa only [map_mul] using! hp.mul hq
    have inv : AnalyticAt ℂ (Inv.inv : Mat → Mat) (matrixWordValue a w) := by
      let b := FreeMonoid.lift (fun j => (x.val j).val) w
      have hb : (b : Mat) = matrixWordValue a w := coe_unitWord (fun j => (x.val j).val) w
      rw [show (Inv.inv : Mat → Mat) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse,← hb]
      exact analyticAt_inverse b
    let tr : Mat →L[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
    exact (tr.analyticAt _).comp (inv.comp (f := fun u : Gen → Mat => matrixWordValue u w) (word w))
  · exact fun y => star_traceWord_adjointCartan y w

/-- A finite collection of trace coordinates has a simultaneous
antiholomorphic expression in the source chart. -/
theorem SurfaceTraceChart.exists_analytic_starTraces_adjointCartan
    {J : Type*} [Fintype J]
    (C : SurfaceTraceChart ι g) (x : Rep) (words : J → FreeMonoid Gen)
    (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source) :
    ∃ F, AnalyticAt ℂ F
        (representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) x)) ∧
      (fun q j => star (representedSurface_traceWord H (words j)
        (representedSurfaceAdjointCartan determinantOneMatrixUnits_star_closed q))) =ᶠ[
          𝓝 (HitchinSlice.orbitMk (G := H) x)]
        F ∘ representedSurface_traceTable C.word := by
  choose F hol agree using fun j => C.exists_analytic_starTrace_adjointCartan x (words j) hx
  refine ⟨fun d j => F j d,analyticAt_pi_iff.mpr hol,?_⟩
  filter_upwards [Filter.eventually_all.mpr agree] with q hq
  exact funext hq

local notation "K" => Fin (Module.finrank ℂ Mat)
local notation "Table" => WordTraceTable K Gen

/-- In the finite trace charts, Cartan conjugation is represented by
the adjoint of a holomorphic germ on the ambient trace space. -/
theorem SurfaceTraceChart.exists_analytic_starTransition_adjointCartan
    (C D : SurfaceTraceChart ι g) (x : Rep)
    (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source) :
    ∃ F : Table → Table,
      AnalyticAt ℂ F (representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) x)) ∧
      (fun q => star (representedSurface_traceTable D.word (cartan q))) =ᶠ[
        𝓝 (HitchinSlice.orbitMk (G := H) x)] F ∘ representedSurface_traceTable C.word := by
  let J := (K × K) ⊕ ((K × K × K) ⊕ (Gen × K))
  let words : J → FreeMonoid Gen := fun z =>
    match z with
    | .inl (i,j) => D.word j * D.word i
    | .inr (.inl (i,j,k)) => D.word k * (D.word i * D.word j)
    | .inr (.inr (j,k)) => D.word k * FreeMonoid.of j
  let pack : (J → ℂ) →ₗ[ℂ] Table :=
    { toFun := fun p => ((Matrix.of fun i j => p (.inl (i,j)),
        fun i j k => p (.inr (.inl (i,j,k)))),fun j k => p (.inr (.inr (j,k))))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := pack.toContinuousLinearMap
  obtain ⟨F,hol,agree⟩ := C.exists_analytic_starTraces_adjointCartan x words hx
  refine ⟨L ∘ F,(L.analyticAt _).comp hol,?_⟩
  filter_upwards [agree] with q hq
  change star (representedSurface_traceTable D.word (cartan q)) =
    L (F (representedSurface_traceTable C.word q))
  change _ = F (representedSurface_traceTable C.word q) at hq
  rw [← hq]
  apply Prod.ext
  · apply Prod.ext
    · ext i j
      rfl
    · rfl
  · rfl

/-- In smooth Betti coordinates compatible with the trace charts, the
Cartan comparison reverses multiplication by the imaginary unit. -/
theorem SurfaceTraceChart.adjointCartan_fderiv_anticommutes
    {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (C D : SurfaceTraceChart ι g) (x : Rep) (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source)
    (p : V) (orbit : V → Orbit) (γ : V → W)
    (traceSource : V → Table) (traceTarget : W → Table)
    (center : orbit p = HitchinSlice.orbitMk (G := H) x)
    (cont : ContinuousAt orbit p)
    (source_eq : traceSource =ᶠ[𝓝 p] representedSurface_traceTable C.word ∘ orbit)
    (target_eq : traceTarget ∘ γ =ᶠ[𝓝 p] representedSurface_traceTable D.word ∘ cartan ∘ orbit)
    (source_hol : AnalyticAt ℂ traceSource p)
    (target_hol : DifferentiableAt ℂ traceTarget (γ p))
    (injective : Function.Injective (fderiv ℂ traceTarget (γ p)))
    (real_diff : DifferentiableAt ℝ γ p) :
    ∀ v, fderiv ℝ γ p (Complex.I • v) = -(Complex.I • fderiv ℝ γ p v) := by
  obtain ⟨F,hol,agree⟩ := C.exists_analytic_starTransition_adjointCartan D x hx
  have near : Tendsto orbit (𝓝 p) (𝓝 (HitchinSlice.orbitMk (G := H) x)) := by
    rw [← center]
    exact cont
  have hol' : AnalyticAt ℂ F (traceSource p) := by
    rw [source_eq.self_of_nhds,Function.comp_apply,center]
    exact hol
  have hcont : Continuous (star : Table → Table) := continuous_star
  letI : @ContinuousStar Table (inferInstance : PseudoMetricSpace Table).toUniformSpace.toTopologicalSpace
      (inferInstance : StarAddMonoid Table).toStar := ⟨hcont⟩
  apply fderiv_anticommutes_of_star_comp real_diff target_hol injective (hol'.comp source_hol).differentiableAt
  filter_upwards [source_eq,target_eq,near.eventually agree] with z hz htarget htransition
  change star (representedSurface_traceTable D.word (cartan (orbit z))) =
    F (representedSurface_traceTable C.word (orbit z)) at htransition
  change traceTarget (γ z) = star (F (traceSource z))
  rw [show traceTarget (γ z) = representedSurface_traceTable D.word (cartan (orbit z)) from htarget,
    show traceSource z = representedSurface_traceTable C.word (orbit z) from hz,← htransition,star_star]

section MarkedComparison

open SemisimpleEnergy
open scoped Manifold ContDiff

variable {E B X S V W Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Z] [ChartedSpace W Z]
  {f : X → S}

/-- Cartan-related markings have the same Gauss–Manin lift and opposite
pulled-back Betti complex structures. The trace charts supply the
antilinearity of the change of Betti coordinates. -/
theorem SurfaceTraceChart.markedComparison_of_adjointCartan
    (C D : SurfaceTraceChart ι g) (x : Rep) (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source)
    (z : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f z)
    (m₁ : Diffeomorph 𝓘(ℝ,E) ((𝓘(ℝ,B)).prod 𝓘(ℝ,V)) X (S × Y) ω)
    (m₂ : Diffeomorph 𝓘(ℝ,E) ((𝓘(ℝ,B)).prod 𝓘(ℝ,W)) X (S × Z) ω)
    (over₁ : ∀ y, (m₁ y).1 = f y) (over₂ : ∀ y, (m₂ y).1 = f y)
    (orbit : V → Orbit) (γ : V → W) (traceSource : V → Table) (traceTarget : W → Table)
    (overlap : markedProductCoordinates m₂ z =ᶠ[𝓝 z]
      Prod.map (id : B → B) γ ∘ markedProductCoordinates m₁ z) :
    let p := (markedProductCoordinates m₁ z z).2
    orbit p = HitchinSlice.orbitMk (G := H) x →
    ContinuousAt orbit p →
    (traceSource =ᶠ[𝓝 p] representedSurface_traceTable C.word ∘ orbit) →
    (traceTarget ∘ γ =ᶠ[𝓝 p] representedSurface_traceTable D.word ∘ cartan ∘ orbit) →
    AnalyticAt ℂ traceSource p →
    DifferentiableAt ℂ traceTarget (γ p) →
    Function.Injective (fderiv ℂ traceTarget (γ p)) →
    DifferentiableAt ℝ γ p →
    markedGaussManinLift m₁ (by simp) over₁ z hf = markedGaussManinLift m₂ (by simp) over₂ z hf ∧
      markedVerticalComplexStructure m₁ over₁ z hf (Complex.I • LinearMap.id) =
        -markedVerticalComplexStructure m₂ over₂ z hf (Complex.I • LinearMap.id) := by
  dsimp only
  intro center cont source_eq target_eq source_hol target_hol injective real_diff
  apply markedComparison_of_conjugateChange z hf m₁ m₂ over₁ over₂ real_diff overlap
  exact C.adjointCartan_fderiv_anticommutes D x hx _ orbit γ traceSource traceTarget
    center cont source_eq target_eq source_hol target_hol injective real_diff

end MarkedComparison

end NonlinearHodge.PaperGeometry.RelativeHolonomy
