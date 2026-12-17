import ComplexFiberBundle.Geometry.HodgeVariation.AdjointLiftContinuity
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Charts G Z η} {e : η}

open NzLean.Algebra.SemisimpleAdjointCovering

variable (h : ComplexSemisimple H e)
theorem op_unit {A : Op Z} (ha : Function.Bijective A) : IsUnit A := by
  let f := (LinearEquiv.ofBijective A.toLinearMap ha).toContinuousLinearEquiv
  exact ⟨⟨A,f.symm.toContinuousLinearMap,ContinuousLinearMap.ext (fun x => f.apply_symm_apply x),
    ContinuousLinearMap.ext (fun x => f.symm_apply_apply x)⟩,rfl⟩

omit [FiniteDimensional ℂ Z] in
theorem op_inverse {A B : Op Z} (hab : A * B = 1) (hba : B * A = 1) :
    Ring.inverse A = B :=
  Ring.inverse_unit (⟨A,B,hab,hba⟩ : (Op Z)ˣ)

omit [FiniteDimensional ℂ Z] in
theorem op_inverse_id {A : Op Z} (ha : IsUnit A) :
    A * Ring.inverse A = 1 ∧ Ring.inverse A * A = 1 := by
  obtain ⟨u,rfl⟩ := ha
  rw [Ring.inverse_unit]
  exact ⟨u.val_inv,u.inv_val⟩

omit [FiniteDimensional ℂ Z] in
include h in
theorem inverse_adjoint (x : G) :
    Ring.inverse (adjointAt H e x) = adjointAt H e x⁻¹ :=
  op_inverse (h.ad_mul_inv x) (h.ad_inv_mul x)

include h in
theorem inverse_adjoint_tendsto {ι : Type*} {l : Filter ι} {g : ι → G} {A : Op Z}
    (ha : Tendsto (fun i => adjointAt H e (g i)) l (𝓝 A)) (hb : IsUnit A) :
    Tendsto (fun i => adjointAt H e (g i)⁻¹) l (𝓝 (Ring.inverse A)) := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  have hd := (differentiableAt_id (𝕜 := ℂ) (x := A)).inverse hb
  simpa only [Function.comp_def,id_eq,h.inverse_adjoint] using hd.continuousAt.tendsto.comp ha

structure GaugeLimit (H : Charts G Z η) (e : η) (a : ℕ → ℂ → G) (A : ℂ → Op Z)
    (U : Set ℂ) : Prop where
  openSet : IsOpen U
  cont : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, ContinuousAt (a p.1) p.2
  limit : ∀ z ∈ U, Tendsto (fun p : ℕ × ℂ => adjointAt H e (a p.1 p.2))
    (atTop ×ˢ 𝓝 z) (𝓝 (A z))
  bij : ∀ z ∈ U, Function.Bijective (A z)
  bracket : ∀ z ∈ U, ∀ x y, A z (tangentBracket H e x y) = tangentBracket H e (A z x) (A z y)
  hol : ∀ z ∈ U, DifferentiableAt ℂ A z
  eventuallyHol : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
    DifferentiableAt ℂ (fun y => adjointAt H e (a p.1 y)) p.2

namespace LiftChart
variable (K : LiftChart H e)

def correction (g : G) (T : Op Z) := K.lift (adjointAt H e g * Ring.inverse T)
def corrected (g : G) (T : Op Z) := (K.correction g T)⁻¹ * g

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem cancel_corrected (g : G) (T : Op Z) :
    g * (K.corrected g T)⁻¹ = K.correction g T := by
  simp [corrected]

include h in
omit [FiniteDimensional ℂ Z] in
theorem exact_correction :
    ∀ᶠ R : Op Z in 𝓝 1, ∀ (g : G) (T : Op Z), Function.Bijective T →
    (∀ x y, T (tangentBracket H e x y) = tangentBracket H e (T x) (T y)) →
    IsUnit T → R = adjointAt H e g * Ring.inverse T →
    adjointAt H e (K.corrected g T) = T := by
  filter_upwards [K.right] with R hR g T ht hb hu hr
  subst R
  have hi (x : Z) : T (Ring.inverse T x) = x :=
    DFunLike.congr_fun (op_inverse_id hu).1 x
  have hj (x y) : Ring.inverse T (tangentBracket H e x y) =
      tangentBracket H e (Ring.inverse T x) (Ring.inverse T y) := by
    apply ht.1
    rw [hi,hb,hi,hi]
  have hl : adjointAt H e (K.correction g T) = adjointAt H e g * Ring.inverse T := by
    apply hR
    intro x y
    change adjointAt H e g (Ring.inverse T (tangentBracket H e x y)) = _
    rw [hj,h.adjoint_bracket]
    rfl
  have hs : adjointAt H e (K.correction g T) * T = adjointAt H e g := by
    rw [hl,mul_assoc,(op_inverse_id hu).2,mul_one]
  rw [corrected,h.ad_mul,← hs,← mul_assoc,h.ad_inv_mul,one_mul]

end LiftChart

namespace GaugeLimit

variable {a : ℕ → ℂ → G} {A : ℂ → Op Z} {U : Set ℂ}
    (D : GaugeLimit H e a A U) (K : LiftChart H e) {z : ℂ}
include D

omit [IsTopologicalGroup G] in
theorem error_limit (hz : z ∈ U) :
    Tendsto (fun p : ℕ × ℂ => adjointAt H e (a p.1 p.2) * Ring.inverse (A p.2))
      (atTop ×ˢ 𝓝 z) (𝓝 1) := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  have hu := op_unit (D.bij z hz)
  have hd := ((D.hol z hz).inverse hu).continuousAt.tendsto
  simpa only [Function.comp_def,(op_inverse_id hu).1] using
    (D.limit z hz).mul (hd.comp tendsto_snd)

include h

omit [IsTopologicalGroup G] in
theorem correction_limit (hz : z ∈ U) :
    Tendsto (fun p : ℕ × ℂ => K.correction (a p.1 p.2) (A p.2)) (atTop ×ˢ 𝓝 z) (𝓝 1) :=
  (K.lift_tendsto h).comp (D.error_limit hz)

theorem correct_near (hz : z ∈ U) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
    adjointAt H e (K.corrected (a p.1 p.2) (A p.2)) = A p.2 ∧
    ContinuousAt (fun y => K.corrected (a p.1 y) (A y)) p.2 := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  filter_upwards [(D.error_limit hz).eventually (K.exact_correction h),
    (D.error_limit hz).eventually (K.lift_regular h),D.cont z hz,
    tendsto_snd.eventually (show ∀ᶠ w in 𝓝 z, w ∈ U from D.openSet.mem_nhds hz)]
    with p hp hr hc hy
  have hu := op_unit (D.bij p.2 hy)
  refine ⟨hp _ _ (D.bij p.2 hy) (D.bracket p.2 hy) hu rfl,?_⟩
  have he := (h.adjoint_continuous.continuousAt.comp hc).mul
    ((D.hol p.2 hy).inverse hu).continuousAt
  have h₁ : ContinuousAt (fun y => K.correction (a p.1 y) (A y)) p.2 := hr.1.tendsto.comp he.tendsto
  exact h₁.inv.mul hc

end GaugeLimit

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
