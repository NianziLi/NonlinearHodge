import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernHorizontal

/-! # Smooth Chern coefficients in a finite frame for the infinitesimal symmetries -/

noncomputable section
open Complex
open scoped BigOperators Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

/-- A local real frame expression for the paper's smooth Kᶜ-valued (0,1)
coefficient. Independence of the finitely many fields is unnecessary. -/
structure SmoothFrameCoefficients (D : OperatorCoefficients B K) (U : Set (B × V)) where
  size : ℕ
  field : Fin size → K
  smoothField : ∀ j, ContDiff ℝ ∞ (field j).val
  reCoeff : Fin size → (B × B) → ℝ
  imCoeff : Fin size → (B × B) → ℝ
  reSmooth : ∀ j, ContDiffOn ℝ ∞ (fun p : (B × V) × B => reCoeff j (p.1.1,p.2)) (U ×ˢ Set.univ)
  imSmooth : ∀ j, ContDiffOn ℝ ∞ (fun p : (B × V) × B => imCoeff j (p.1.1,p.2)) (U ×ˢ Set.univ)
  expansion : ∀ p ∈ U, ∀ b, spanValue D p.1 b = split K direct
    (∑ j, reCoeff j (p.1,b) • field j, ∑ j, imCoeff j (p.1,b) • field j)

omit [IsScalarTower ℝ ℂ B] in
theorem SmoothFrameCoefficients.smooth_real {D : OperatorCoefficients B K} {U : Set (B × V)}
    (F : SmoothFrameCoefficients direct D U) :
    ContDiffOn ℝ ∞ (fun z : (B × V) × B => realHorizontalCoefficient K direct
      (fun s => spanValue D s z.2) z.1) (U ×ˢ Set.univ) := by
  let a := fun z : (B × V) × B => ∑ j, F.reCoeff j (z.1.1,z.2) • (F.field j).val z.1.2
  have hs : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) := by
    apply ContDiffOn.sum
    intro j _
    exact (F.reSmooth j).smul ((F.smoothField j).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  apply (hs.add hs).congr
  intro z hz
  dsimp only [realHorizontalCoefficient]
  rw [F.expansion z.1 hz.1 z.2, conjugate_split]
  let u : K := ∑ j, F.reCoeff j (z.1.1,z.2) • F.field j
  let v : K := ∑ j, F.imCoeff j (z.1.1,z.2) • F.field j
  change (u.val z.1.2 + I • (-v.val z.1.2)) + (u.val z.1.2 + I • v.val z.1.2) = a z + a z
  have hu : u.val z.1.2 = a z := by
    let ev : K →ₗ[ℝ] V := (LinearMap.proj z.1.2).comp K.subtype
    change ev (∑ j, F.reCoeff j (z.1.1,z.2) • F.field j) = _
    simp only [map_sum, map_smul]
    rfl
  rw [hu, smul_neg]
  abel

omit [IsScalarTower ℝ ℂ B] in
/-- The conjugated (1,0) coefficient is also smooth in a smooth K-frame. -/
theorem SmoothFrameCoefficients.smooth_hol {D : OperatorCoefficients B K} {U : Set (B × V)}
    (F : SmoothFrameCoefficients direct D U) :
    ContDiffOn ℝ ∞ (fun z : (B × V) × B => chernCoefficient direct D z.1.1 z.2 z.1.2)
      (U ×ˢ Set.univ) := by
  let re := fun z : (B × V) × B => ∑ j, F.reCoeff j (z.1.1,z.2) • (F.field j).val z.1.2
  let im := fun z : (B × V) × B => ∑ j, F.imCoeff j (z.1.1,z.2) • (F.field j).val z.1.2
  have hr : ContDiffOn ℝ ∞ re (U ×ˢ Set.univ) := by
    apply ContDiffOn.sum
    intro j _
    exact (F.reSmooth j).smul ((F.smoothField j).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hi : ContDiffOn ℝ ∞ im (U ×ˢ Set.univ) := by
    apply ContDiffOn.sum
    intro j _
    exact (F.imSmooth j).smul ((F.smoothField j).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  apply (hr.add (hi.neg.const_smul I)).congr
  intro z hz
  change (conjugate K direct (spanValue D z.1.1 z.2)).val z.1.2 = _
  rw [F.expansion z.1 hz.1 z.2, conjugate_split]
  let ev : K →ₗ[ℝ] V := (LinearMap.proj z.1.2).comp K.subtype
  change ev (∑ j, F.reCoeff j (z.1.1,z.2) • F.field j) +
    I • (- ev (∑ j, F.imCoeff j (z.1.1,z.2) • F.field j)) = _
  simp only [map_sum, map_smul]
  rfl

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- Fixing the base tangent in a jointly smooth chart coefficient gives
the differentiability used by the Lie bracket calculations. -/
theorem fixed_tangent_differentiable {U : Set (B × V)} (hU : IsOpen U)
    {F : (B × V) × B → V} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ))
    {p : B × V} (hp : p ∈ U) (b : B) : DifferentiableAt ℝ (fun y => F (y,b)) p := by
  have ht : (p,b) ∈ U ×ˢ Set.univ := ⟨hp, Set.mem_univ b⟩
  have hd := (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ht)).differentiableAt (by simp)
  exact hd.comp p (differentiableAt_id.prodMk (differentiableAt_const b))


end NonlinearHodge.PaperGeometry.ChernConnection
