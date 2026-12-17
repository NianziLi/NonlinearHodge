import ComplexFiberBundle.Geometry.ChernConnections.ChernVerticalForm
import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryInfinitesimalIsometries

/-! # Preservation by the Chern lift from actual local isometries -/

noncomputable section
open Filter Complex
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0) {f : X → S}
    (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)
    (Ω : VerticalForm (E := E) (B := B) f) (form : V → V →L[ℝ] V →L[ℝ] ℝ)

/-- Local families of fiber isometries supply the infinitesimal symmetry
needed by the construction of Proposition 4.12. In a unitary chart the
actual global real lift preserves the given vertical form, with the
same purity and relative holomorphicity as the Chern construction. -/
theorem TangentUnitaryAtlas.chern_of_local_isometries
    (unitary : A.IsUnitaryFor direct Ω form)
    (frames : ∀ i, SmoothFrameCoefficients direct (A.coeff i) (A.charts i).chart.target)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (hform : ∀ z, DifferentiableAt ℝ form z)
    (isometries : ∀ G : K, ∀ z : V, ∃ F : ℝ × V → V,
      ContDiffAt ℝ 2 F (0,z) ∧
      (fun y => F (0,y)) =ᶠ[𝓝 z] id ∧
      UnitaryProduct.velocity F =ᶠ[𝓝 z] G.val ∧
      ∀ v w, (fun t : ℝ => form (F (t,z))
        (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))) =ᶠ[𝓝 0] fun _ => form z v w) :
    A.ChartSmooth direct (A.horizontal direct) ∧
    (∀ x b, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x (A.horizontal direct x b) = b) ∧
    (∀ i (x : (A.charts i).chart.source) b,
      quotientProjection (LinearMap.fst ℂ B V) (conjugateVector (A.inChart10 direct i x b)) =
        (productDbar (A.coeff i) ((A.charts i).chart x.val)).val (toConj ((A.charts i).baseJac x b))) ∧
    (∀ i b (p : B × V), p ∈ (A.charts i).chart.target → ∀ v : V,
      MixedBracket.projected (A.globalHolVertical direct i b) b p (0,v) = 0) ∧
    (∀ i b (p : B × V), p ∈ (A.charts i).chart.target → ∀ v w : V,
      A.relativeLie direct Ω i b p v w = 0) := by
  apply A.chern_in_unitary_frames direct Ω form frames unitary hol
  · intro z u t
    exact ((hform z).clm_apply (differentiableAt_const u)).clm_apply
      (differentiableAt_const t)
  · intro G hG z u t
    obtain ⟨F,hF,idF,eq,iso⟩ := isometries ⟨G,hG⟩ z
    have h := UnitaryProduct.lieDerivative_velocity_eq_zero form F z u t
      (hform z) hF idF (iso u t)
    unfold UnitaryProduct.lieDerivative VectorField.lieBracket at h ⊢
    dsimp only [] at h ⊢
    change UnitaryProduct.velocity F =ᶠ[𝓝 z] G at eq
    rw [← eq.fderiv_eq, ← eq.eq_of_nhds]
    exact h

/-- The Lie derivative of the given vertical form along the horizontal
lift of a base vector field, evaluated on arbitrary vertical fields. -/
def TangentUnitaryAtlas.relativeLieOnFields (i : ι) (b : B → B)
    (U W : B × V → V) (p : B × V) : ℝ :=
  let H : B × V → B × V := fun z => (b z.1,A.globalRealVertical direct i (b z.1) z)
  fderiv ℝ (fun z => A.formCoefficient direct Ω i z (U z) (W z)) p (H p) -
    A.formCoefficient direct Ω i p (VectorField.lieBracket ℝ H (fun z => (0,U z)) p).2 (W p) -
    A.formCoefficient direct Ω i p (U p) (VectorField.lieBracket ℝ H (fun z => (0,W z)) p).2

/-- Freeze the base direction and the vertical arguments at the point.
This transfers preservation on constant directions to the Lie derivative
along the lifted base field. -/
theorem TangentUnitaryAtlas.relativeLieOnFields_eq
    (unitary : A.IsUnitaryFor direct Ω form)
    (i : ι) (b : B → B) {U W : B × V → V} {p : B × V}
    (hp : p ∈ (A.charts i).chart.target)
    (hform : DifferentiableAt ℝ form p.2)
    (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p)
    (hH : DifferentiableAt ℝ (fun z : B × V =>
      (b z.1,A.globalRealVertical direct i (b z.1) z)) p)
    (hK : DifferentiableAt ℝ (fun z : B × V =>
      (b p.1,A.globalRealVertical direct i (b p.1) z)) p) :
    A.relativeLieOnFields direct Ω i b U W p =
      A.relativeLie direct Ω i (b p.1) p (U p) (W p) := by
  let H : B × V → B × V := fun z => (b z.1,A.globalRealVertical direct i (b z.1) z)
  let K₀ : B × V → B × V := fun z => (b p.1,A.globalRealVertical direct i (b p.1) z)
  have hHK (v : V) : (fderiv ℝ H p (0,v)).2 = (fderiv ℝ K₀ p (0,v)).2 := by
    let j : V → B × V := fun z => (p.1,z)
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ B V) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have hl : HasFDerivAt H (fderiv ℝ H p) (j p.2) := hH.hasFDerivAt
    have hr : HasFDerivAt K₀ (fderiv ℝ K₀ p) (j p.2) := hK.hasFDerivAt
    have eq := ((hl.comp p.2 hj).fderiv).symm.trans (hr.comp p.2 hj).fderiv
    exact congrArg (fun M : V →L[ℝ] (B × V) => (M v).2) eq
  have germ (U W : B × V → V) :
      (fun z => A.formCoefficient direct Ω i z (U z) (W z)) =ᶠ[𝓝 p]
        (fun z => form z.2 (U z) (W z)) := by
    filter_upwards [(A.charts i).chart.open_target.mem_nhds hp] with z hz
    exact A.formCoefficient_eq direct Ω form unitary i hz _ _
  unfold TangentUnitaryAtlas.relativeLieOnFields TangentUnitaryAtlas.relativeLie
  dsimp only []
  rw [(germ U W).fderiv_eq, (germ (fun _ => U p) (fun _ => W p)).fderiv_eq]
  simp only [A.formCoefficient_eq direct Ω form unitary i hp]
  exact UnitaryProduct.lieDerivativeOnVerticalFields_eq hform hU hW (H := H) (H' := K₀) rfl hHK

end NonlinearHodge.PaperGeometry.ChernConnection
