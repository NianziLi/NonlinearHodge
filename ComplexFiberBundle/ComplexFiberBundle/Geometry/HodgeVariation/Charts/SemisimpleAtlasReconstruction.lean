import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleBaseChange
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsMorphisms
import ComplexFiberBundle.Geometry.ComplexBundles.TangentSequence

/-! # Semisimple reconstruction on the vertical tangent of a Higgs bundle -/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

section Transport

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  (e : U ≃ₗ[ℝ] V) (A B : V →ₗ[ℝ] V)

/-- Express a relative complex structure in the original vertical tangent. -/
def transportEnd : U →ₗ[ℝ] U := e.symm.toLinearMap.comp (A.comp e.toLinearMap)

@[simp] theorem transportEnd_map (v : U) : e (transportEnd e A v) = A (e v) :=
  e.apply_symm_apply _

theorem twist_transport (v : U) :
    e (HitchinTwist.twist (transportEnd e A) (transportEnd e B) v) =
      HitchinTwist.twist A B (e v) := by
  simp [HitchinTwist.twist]

theorem inverse_transport (v : U) :
    e (HitchinTwist.inverse (transportEnd e A) (transportEnd e B) v) =
      HitchinTwist.inverse A B (e v) := by
  simp [HitchinTwist.inverse]

end Transport

universe u
variable {S : ComplexManifold.{u}} (D : HiggsMorphisms.Object S) (x : D.total.carrier)
  {W V H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

/-- The actual Higgs field, with its codomain restricted to the kernel of df. -/
def verticalHiggs (μ : S.model) :
    TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x :=
  ⟨D.theta x μ,D.vertical x μ⟩

variable {D x}
  (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
  (hx : x ∈ a.chart.source)

local notation "U" => TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x

/-- In an adapted chart, a real right inverse of df is specified by its
fiber coefficient and the unchanged base tangent. -/
def realLift (L : S.model →ₗ[ℝ] W) :
    Splittings.Splitting ((TangentSequence.projection
      (E := D.total.model) (B := S.model) D.projection x).restrictScalars ℝ) := by
  let e := ((a.tangentFrame hx).toLinearEquiv.restrictScalars ℝ)
  refine ⟨e.symm.toLinearMap.comp (L.prod LinearMap.id),?_⟩
  intro μ
  change TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
    (e.symm (L μ, μ)) = μ
  rw [← a.tangentFrame_snd hx]
  exact congrArg Prod.snd (e.apply_symm_apply (L μ,μ))

/-- The difference of two actual lifts is computed by subtracting their
fiber coefficients. -/
theorem verticalFrame_difference (L M : S.model →ₗ[ℝ] W) (μ : S.model) :
    a.verticalFrame hx (Splittings.difference (realLift a hx M) (realLift a hx L) μ) =
      L μ - M μ := by
  let e := a.tangentFrame hx
  change (e (e.symm (L μ,μ) - e.symm (M μ,μ))).1 = _
  rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
  rfl

/-- The linear model of the physical vertical tangent is the composite of
the derivative of the adapted Higgs chart and the derivative of the chart
change to the smooth isomonodromy model. -/
def reconstructionFrame (e : W ≃L[ℝ] V) : U ≃ₗ[ℝ] V :=
  ((a.verticalFrame hx).restrictScalars ℝ).trans e.toLinearEquiv

variable {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W}
  {y : H × K}
  (c : SmoothChartAt energy q transition field Z (D.projection x |> chartAt S.model (D.projection x)) y)

/-- The two reconstruction equations on the native vertical tangent, in one
adapted chart at a smooth point. The hypotheses identify the Higgs and
Gauss–Manin coefficients in that chart. A symplectic correction is defined
by testing the pulled-back Levi pairing against every native vertical vector. -/
theorem adapted_reconstruction (anti : S.model → U)
    (hθ : ∀ μ, reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ)
    (hanti : ∀ μ, reconstructionFrame a hx c.comparison (anti μ) = c.dbarDifference μ) :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    let θ := verticalHiggs D x
    let P := fun μ (v : U) => c.IsSymplecticCorrection μ (e v)
    (∀ μ, anti μ = B (A (θ μ)) ∧ θ μ = -(B (A (anti μ)))) ∧
    (∀ μ v, P μ v ↔ v = (2 * Real.sqrt 2) • HitchinTwist.inverse A B (θ μ)) ∧
    (∀ μ v, P μ v → θ μ = (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist A B v) := by
  intro e A B θ P
  have hθ' : ∀ μ, e (θ μ) = c.higgsTangent μ := hθ
  have hanti' : ∀ μ, e (anti μ) = c.dbarDifference μ := hanti
  have hA (v : U) : e (A v) = c.A (e v) := transportEnd_map e c.A.toLinearMap v
  have hB (v : U) : e (B v) = c.B (e v) := transportEnd_map e c.B.toLinearMap v
  have h := c.reconstruction
  refine ⟨fun μ => ⟨e.injective ?_, e.injective ?_⟩, fun μ v => ?_, fun μ v hv => e.injective ?_⟩
  · rw [hB,hA,hθ',hanti',h.dbar]
  · rw [map_neg,hB,hA,hθ',hanti',h.recover_from_dbar]
  · change c.IsSymplecticCorrection μ (e v) ↔ _
    rw [h.symplectic_iff, ← e.injective.eq_iff, map_smul]
    rw [show e (HitchinTwist.inverse A B (θ μ)) =
        HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (e (θ μ)) from
      inverse_transport e c.A.toLinearMap c.B.toLinearMap (θ μ), hθ']
  · rw [hθ',map_smul,show e (HitchinTwist.twist A B v) =
        HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap (e v) from
      twist_transport e c.A.toLinearMap c.B.toLinearMap v]
    exact h.recover_from_partial μ (e v) hv

/-- The Dolbeault relative complex structure is multiplication by i
on the original complex vertical tangent. -/
theorem transport_B (v : U) :
    transportEnd (reconstructionFrame a hx c.comparison) c.B.toLinearMap v = Complex.I • v := by
  let e := reconstructionFrame a hx c.comparison
  apply e.injective
  rw [transportEnd_map]
  change c.B (c.comparison (a.verticalFrame hx v)) =
    c.comparison (a.verticalFrame hx (Complex.I • v))
  rw [c.B_on_chart,(a.verticalFrame hx).map_smul]

/-- The Gauss–Manin lift and its holomorphic part are real splittings of
the actual tangent sequence. Their difference is the native vertical
correction from the semisimple chart computation. -/
theorem dbar_lift_difference (μ : S.model)
    (hθ : reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let s := chartAt S.model (D.projection x) (D.projection x)
    let L := flatCoefficient transition s (q s y) c.comparison
    let M := (LinearMap.id : W →ₗ[ℝ] W)
    let Lh : S.model →ₗ[ℝ] W :=
      ((2 : ℂ)⁻¹ • (LinearMap.id : W →ₗ[ℝ] W)).comp
        (L - (Complex.I • M).comp (L.comp (Complex.I • (LinearMap.id : S.model →ₗ[ℝ] S.model))))
    Splittings.difference (realLift a hx Lh) (realLift a hx L) μ =
      Complex.I • A (verticalHiggs D x μ) := by
  intro e A s L M Lh
  apply e.injective
  have hLh : Lh μ = holomorphicPart L μ := rfl
  have lhs : e (Splittings.difference (realLift a hx Lh) (realLift a hx L) μ) =
      c.dbarDifference μ := by
    change c.comparison (a.verticalFrame hx
      (Splittings.difference (realLift a hx Lh) (realLift a hx L) μ)) = _
    rw [verticalFrame_difference a hx L Lh μ,hLh]
    rfl
  have rhs : e (Complex.I • A (verticalHiggs D x μ)) = c.B (c.A (c.higgsTangent μ)) := by
    rw [← transport_B a hx c,transportEnd_map]
    rw [show e (A (verticalHiggs D x μ)) = c.A (e (verticalHiggs D x μ)) from
      transportEnd_map e c.A.toLinearMap _, hθ]
    rfl
  rw [lhs,rhs,c.dbar_eq]


/-- As a real-linear map into the native vertical tangent, the Higgs
field is the restriction of the holomorphic field to the kernel of df. -/
def verticalHiggsLinear : S.model →ₗ[ℝ] U :=
  ((D.theta x).toLinearMap.codRestrict
    (TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x)
    (fun μ => D.vertical x μ)).restrictScalars ℝ

/-- The symplectic lift on the actual tangent sequence is obtained by
subtracting the explicit twisted vertical correction from the flat lift.
The formula is linear in the base tangent. -/
def reconstructedSymplecticLift
    (flat : Splittings.Splitting ((TangentSequence.projection
      (E := D.total.model) (B := S.model) D.projection x).restrictScalars ℝ)) :
    Splittings.Splitting ((TangentSequence.projection
      (E := D.total.model) (B := S.model) D.projection x).restrictScalars ℝ) :=
  let e := reconstructionFrame a hx c.comparison
  let A := transportEnd e c.A.toLinearMap
  let B := transportEnd e c.B.toLinearMap
  Splittings.translate flat (-(2 * Real.sqrt 2) •
    ((HitchinTwist.inverse A B).comp verticalHiggsLinear))

/-- The actual reconstructed splitting is characterized by the
symplectic horizontal equation, and recovers the original Higgs field
through the same twisting map. -/
theorem reconstructedSymplecticLift_spec
    (flat : Splittings.Splitting ((TangentSequence.projection
      (E := D.total.model) (B := S.model) D.projection x).restrictScalars ℝ))
    (hθ : ∀ μ, reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let L := reconstructedSymplecticLift a hx c flat
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    let d := Splittings.difference L flat
    (∀ μ, c.IsSymplecticCorrection μ (e (d μ))) ∧
    (∀ μ, verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist A B (d μ)) ∧
    ∀ L', (∀ μ, c.IsSymplecticCorrection μ (e (Splittings.difference L' flat μ))) → L' = L := by
  intro L e A B d
  have h : ∀ μ, d μ = (2 * Real.sqrt 2) • HitchinTwist.inverse A B (verticalHiggs D x μ) := by
    intro μ
    apply Subtype.ext
    change flat.val μ - ((-(2 * Real.sqrt 2) •
      HitchinTwist.inverse A B (verticalHiggs D x μ) : U).val + flat.val μ) = _
    rw [neg_smul]
    change flat.val μ - (-(((2 * Real.sqrt 2) •
      HitchinTwist.inverse A B (verticalHiggs D x μ) : U).val) + flat.val μ) = _
    abel
  have hs (μ : S.model) : c.IsSymplecticCorrection μ (e (d μ)) := by
    rw [c.reconstruction.symplectic_iff]
    refine (congrArg e (h μ)).trans ?_
    rw [map_smul]
    rw [show e (HitchinTwist.inverse A B (verticalHiggs D x μ)) =
        HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (e (verticalHiggs D x μ)) from
      inverse_transport e c.A.toLinearMap c.B.toLinearMap _,hθ]
  have recover (μ : S.model) :
      verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist A B (d μ) := by
    apply e.injective
    rw [map_smul,show e (HitchinTwist.twist A B (d μ)) =
      HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap (e (d μ)) from
        twist_transport e c.A.toLinearMap c.B.toLinearMap _,hθ]
    exact c.reconstruction.recover_from_partial μ _ (hs μ)
  refine ⟨hs,recover,?_⟩
  intro L' hL'
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  have iff' := c.reconstruction.symplectic_iff
  have e' := e.injective ((iff' μ _).mp (hL' μ) |>.trans ((iff' μ _).mp (hs μ)).symm)
  have eq : flat.val μ - L'.val μ = flat.val μ - L.val μ := congrArg Subtype.val e'
  calc
    L'.val μ = flat.val μ - (flat.val μ - L'.val μ) := by abel
    _ = flat.val μ - (flat.val μ - L.val μ) := by rw [eq]
    _ = L.val μ := by abel

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
