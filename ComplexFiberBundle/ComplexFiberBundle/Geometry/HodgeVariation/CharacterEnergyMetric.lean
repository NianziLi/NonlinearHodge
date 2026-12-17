import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamCoordinates
import ComplexFiberBundle.Geometry.Energy.SemisimpleFixedPotential

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {C : CurveCoordinates A}

variable (E : SmoothPart L C → ℝ) (B : QuotientChart L C)

/-- A single scalar function in the given de Rham quotient chart. -/
def energyIn (z : Coord B.D.dim) : ℝ := by
  classical
  exact if h : z ∈ B.D.region then E (chartPoint B ⟨z,h⟩) else 0

theorem energyIn_apply (b : B.D.Pts) :
    energyIn E B b.val = E (chartPoint B b) := by
  simp only [energyIn,dite_eq_left b.property]

def SmoothEnergy : Prop :=
  ∀ (B : QuotientChart L C) (b : B.D.Pts), ContDiffAt ℝ ∞ (energyIn E B) b.val

section Form
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The real bilinear pairing ω(·, i ·) for ω = i∂∂̄e. -/
def leviMetric (e : V → ℝ) (x v w : V) : ℝ :=
  FixedPotential.twoForm e (I • ContinuousLinearMap.id ℝ V) x v (I • w)

theorem leviMetric_change [CompleteSpace W] {e : V → ℝ} {p : W → ℝ} {u : V → W} {x : V}
    (hu : AnalyticAt ℂ u x) (hp : ContDiffAt ℝ 2 p (u x))
    (he : e =ᶠ[𝓝 x] p ∘ u) (v w : V) :
    leviMetric e x v w = leviMetric p (u x) (fderiv ℂ u x v) (fderiv ℂ u x w) := by
  let J := I • ContinuousLinearMap.id ℝ W
  let K := I • ContinuousLinearMap.id ℝ V
  have h : ContDiffAt ℝ 2 u x :=
    (hu.contDiffAt (n := 2)).restrict_scalars ℝ
  have d : DifferentiableAt ℝ (FixedPotential.oneForm p J) (u x) :=
    (((hp.fderiv_right (m := 1) (by norm_num)).clm_comp
      (contDiffAt_const (c := J))).neg).differentiableAt (by norm_num)
  have pull : FixedPotential.oneForm e K =ᶠ[𝓝 x]
      fun z => (FixedPotential.oneForm p J (u z)).comp (fderiv ℝ u z) := by
    filter_upwards [he.eventuallyEq_nhds,(hu.contDiffAt (n := 2)).eventually (by norm_num),
      hu.continuousAt.eventually (hp.eventually (by norm_num))] with z hz dz dp
    apply ContinuousLinearMap.ext
    intro a
    have du := (dz.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
    simp only [FixedPotential.oneForm,neg_apply,ContinuousLinearMap.comp_apply]
    rw [hz.fderiv_eq,fderiv_comp z (dp.differentiableAt (by norm_num)) du.differentiableAt,
      du.fderiv,ContinuousLinearMap.comp_apply]
    change -fderiv ℝ p (u z) (fderiv ℂ u z (I • a)) =
      -fderiv ℝ p (u z) (I • fderiv ℂ u z a)
    rw [map_smul]
  have eq := RelativeSymplectic.alternatingFDeriv_pullback h d pull v (I • w)
  rw [(hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv] at eq
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul] at eq
  simpa only [leviMetric,FixedPotential.twoForm,smul_apply,
    sub_apply,ContinuousLinearMap.flip_apply,smul_eq_mul] using
    congrArg (fun r : ℝ => (2:ℝ)⁻¹ * r) eq

theorem leviMetric_apply {p : W → ℝ} {x : W}
    (hp : ContDiffAt ℝ 2 p x) (v w : W) :
    leviMetric p x v w =
      (fderiv ℝ (fderiv ℝ p) x v w + fderiv ℝ (fderiv ℝ p) x (I • v) (I • w)) / 2 := by
  let J := I • ContinuousLinearMap.id ℝ W
  have d := ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have eq (a b : W) : fderiv ℝ (FixedPotential.oneForm p J) x a b =
      -fderiv ℝ (fderiv ℝ p) x a (I • b) := by
    have h := (d.clm_comp (hasFDerivAt_const (𝕜 := ℝ) J x)).neg.fderiv
    unfold FixedPotential.oneForm
    erw [h]
    simp [J]
  change (2:ℝ)⁻¹ * (fderiv ℝ (FixedPotential.oneForm p J) x v (I • w) -
    fderiv ℝ (FixedPotential.oneForm p J) x (I • w) v) = _
  rw [eq, eq, smul_smul, I_mul_I, neg_one_smul, map_neg, neg_neg,
    (hp.isSymmSndFDerivAt (by norm_num)).eq (I • w) (I • v)]
  ring

end Form

def characterMetric (x v w : Coord B.D.dim) := leviMetric (energyIn E B) x v w

/-- The pairing, evaluated on two variable vectors, is smooth in each
quotient chart, and its two arguments transform by the tangent map.
These properties apply in particular to vectors in the vertical kernel. -/
def IntrinsicMetric : Prop :=
  (∀ (B : QuotientChart L C) (b : B.D.Pts) (v w : Coord B.D.dim),
    ContDiffAt ℝ ∞
      (fun z : Coord B.D.dim × Coord B.D.dim × Coord B.D.dim =>
        characterMetric E B z.1 z.2.1 z.2.2) (b.val,v,w)) ∧
  ∀ (B B' : QuotientChart L C) (b : B.D.Pts) (b' : B'.D.Pts), B.c b = B'.c b' →
    ∀ v w, characterMetric E B b.val v w =
      characterMetric E B' b'.val (fderiv ℂ (B.transition B') b.val v)
        (fderiv ℂ (B.transition B') b.val w)

theorem SmoothEnergy.intrinsic {E : SmoothPart L C → ℝ} (h : SmoothEnergy E) : IntrinsicMetric E := by
  constructor
  · intro B b v w
    let J := I • ContinuousLinearMap.id ℝ (Coord B.D.dim)
    have d := FixedPotential.twoForm_smooth J (h B b)
    exact ((d.comp (b.val,v,w) contDiffAt_fst).clm_apply
      (contDiffAt_fst.comp (b.val,v,w) contDiffAt_snd)).clm_apply
        ((contDiffAt_snd.comp (b.val,v,w) contDiffAt_snd).const_smul I)
  intro B B' b b' hb v w
  have hm : b.val ∈ B.overlap B' := ⟨b,⟨b',hb.symm⟩,rfl⟩
  have ht : AnalyticAt ℂ (B.transition B') b.val :=
    MultiComplexRegularity.differentiableOn_analyticOnNhd (B.open_overlap B')
      (fun _ hx => (B.differentiableAt_transition B' (classifying_stable L C) hx).differentiableWithinAt)
      _ hm
  have hc := B.transition_apply B' b b' hb
  have hs : ContDiffAt ℝ 2 (energyIn E B') (B.transition B' b.val) := by
    rw [hc]; exact (h B' b').of_le (by simp)
  have he : energyIn E B =ᶠ[𝓝 b.val] energyIn E B' ∘ B.transition B' := by
    filter_upwards [(B.open_overlap B').mem_nhds hm] with z hz
    obtain ⟨a,⟨a',ha⟩,rfl⟩ := hz
    rw [Function.comp_apply,B.transition_apply B' a a' ha.symm,energyIn_apply,energyIn_apply]
    exact congrArg E (Subtype.ext ha.symm)
  unfold characterMetric
  rw [leviMetric_change ht hs he,hc]


end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
