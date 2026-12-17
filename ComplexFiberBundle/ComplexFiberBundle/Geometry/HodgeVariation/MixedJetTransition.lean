import ComplexFiberBundle.Geometry.HodgeVariation.JetReparametrize

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect.CompactJet SmoothKernel CurveStokes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace LinearizedHodge
open RotateSemiharmonicLift.HiggsData

variable {X ι α : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {k : ℕ}

private theorem form_change {ρ : ℂ → ℂ} (hρ : ContDiff ℝ ∞ ρ) (i q : ι) (η : ℕ → ↥(forms J ρ))
    {U V : Set ℂ} (hU : IsOpen U) (hs : U ⊆ (overlap j i q).source)
    (hi : MapsTo (overlap j i q) U V)
    (hf : ScalarJets V k (fun n => (η n).val q)) :
    ScalarJets U k (fun n => (η n).val i) := by
  intro l
  let T := overlap j i q
  let e := Module.finBasis ℂ L
  let G (z : ℂ) := J.g i q ((j.e i).symm z)
  let a (r : Fin (Module.finrank ℂ L)) (z : ℂ) := l (G z (e r))
  let D (z : ℂ) := deriv T z
  have hd (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ T z := by
    have h : ContDiffAt ℂ ∞ T z := (overlap_analytic j i q z (hs hz)).contDiffAt
    exact h.restrict_scalars ℝ
  have hd' (z) (hz : z ∈ T.target) : ContDiffAt ℝ 1 T.symm z :=
    overlap_smooth j q i z hz
  have ha (r) (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ (a r) z := by
    have hh : DifferentiableOn ℂ (a r) T.source := by
      intro w hw
      have h := J.hol i q ((j.e i).symm w) ((j.e i).map_target hw.1) hw.2 (e r) l
      rw [(j.e i).right_inv hw.1] at h
      exact h.differentiableWithinAt
    have h : ContDiffAt ℂ ∞ (a r) z :=
      (hh.analyticOnNhd T.open_source z (hs hz)).contDiffAt
    exact h.restrict_scalars ℝ
  have hD (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ D z := by
    have h : ContDiffAt ℂ ∞ D z := (overlap_analytic j i q z (hs hz)).deriv.contDiffAt
    exact h.restrict_scalars ℝ
  have hw (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ (fun w => ρ (D w)) z :=
    hρ.contDiffAt.comp z (hD z hz)
  let t (r : Fin (Module.finrank ℂ L)) (n : ℕ) (z : ℂ) :=
    a r z * e.coord r ((η n).val q (T z))
  have ht (r) : JetBound U k (t r) :=
    (JetBound.reparametrize T hU hs hi hd hd' (hf (e.coord r))).mul hU (ha r)
  apply ((JetBound.sum (v := t) hU ht).mul hU hw).congr hU
  intro n z hz
  have h := (η n).property.2.2 i q ((j.e i).symm z)
    ((j.e i).map_target (hs hz).1) (hs hz).2
  rw [CurveAtlas.jac,(j.e i).right_inv (hs hz).1] at h
  change _ = l ((η n).val i z)
  rw [h,map_smul,smul_eq_mul]
  apply congrArg (fun v => ρ (D z) * v)
  let b := (η n).val q (T z)
  change (∑ r, a r z * e.coord r b) = l (G z b)
  conv_rhs => rw [← e.sum_repr b]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The measured windows have covering interiors. The density and frame
changes are smooth multipliers on overlaps, so local bounds extend to
each compact subset of every chart. -/
theorem ScalarJets.from_form_windows {ρ : ℂ → ℂ} (hρ : ContDiff ℝ ∞ ρ) (i : α → ι) {W : α → Set ℂ}
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (η : ℕ → ↥(forms J ρ)) (h : ∀ a, ScalarJets (interior (W a)) k (fun n => (η n).val (i a))) :
    ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q) := by
  intro q l
  apply JetBound.of_neighborhoods (fun n z hz => (η n).property.2.1 q z hz l)
  intro z hz
  obtain ⟨a,ha,hz'⟩ := hc ((j.e q).symm z)
  let T := overlap j q (i a)
  let U := T.source ∩ T ⁻¹' interior (W a)
  have hU : IsOpen U := T.isOpen_inter_preimage isOpen_interior
  exact ⟨U,hU,⟨⟨hz,ha⟩,hz'⟩,fun _ hy => hy.1.1,
    form_change hρ q (i a) η hU (fun _ hy => hy.1) (fun _ hy => hy.2) (h a) l⟩

theorem ScalarJets.from_mixed_windows (i : α → ι) {W : α → Set ℂ}
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (η : ℕ → MixedForm J) (h : ∀ a, ScalarJets (interior (W a)) k (fun n => (η n).val (i a))) :
    ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q) :=
  ScalarJets.from_form_windows (ρ := fun z => star z * z)
    (Complex.conjCLE.contDiff.mul contDiff_id) i hc η h

theorem ScalarJets.from_hol_windows (i : α → ι) {W : α → Set ℂ}
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (η : ℕ → Hol J) (h : ∀ a, ScalarJets (interior (W a)) k (fun n => (η n).val (i a))) :
    ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q) :=
  ScalarJets.from_form_windows (ρ := id) contDiff_id i hc η h

theorem ScalarJets.from_bar_windows (i : α → ι) {W : α → Set ℂ}
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (η : ℕ → Bar J) (h : ∀ a, ScalarJets (interior (W a)) k (fun n => (η n).val (i a))) :
    ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q) :=
  ScalarJets.from_form_windows (ρ := star) Complex.conjCLE.contDiff i hc η h

end LinearizedHodge

namespace OrbitDefect.CompactJet.JetBound

variable {X ι α : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {k : ℕ}

private theorem deriv_nonzero (j : CurveAtlas X ι) (i q : ι) (z : ℂ)
    (hz : z ∈ (overlap j i q).source) : deriv (overlap j i q) z ≠ 0 := by
  let T := overlap j i q
  have h : DifferentiableAt ℂ T.symm (T z) := overlap_diff j q i _ (T.map_source hz)
  have e : id =ᶠ[𝓝 z] T.symm ∘ T :=
    (T.open_source.eventually_mem hz).mono fun _ hy => (T.left_inv hy).symm
  have h' := ((h.hasDerivAt.comp z (overlap_diff j i q z hz).hasDerivAt).congr_of_eventuallyEq e).deriv
  rw [deriv_id] at h'
  exact right_ne_zero_of_mul_eq_one h'.symm

private theorem beltrami_change (i q : ι) (η : ℕ → BeltramiRep j)
    {U V : Set ℂ} (hU : IsOpen U) (hs : U ⊆ (overlap j i q).source)
    (hi : MapsTo (overlap j i q) U V)
    (hf : JetBound V k (fun n => (η n).v q)) :
    JetBound U k (fun n => (η n).v i) := by
  let T := overlap j i q
  let D (z : ℂ) := deriv T z
  have hd (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ T z := by
    have h : ContDiffAt ℂ ∞ T z := (overlap_analytic j i q z (hs hz)).contDiffAt
    exact h.restrict_scalars ℝ
  have hd' (z) (hz : z ∈ T.target) : ContDiffAt ℝ 1 T.symm z :=
    overlap_smooth j q i z hz
  have hn (z) (hz : z ∈ U) : D z ≠ 0 := deriv_nonzero j i q z (hs hz)
  have hD (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ D z := by
    have h : ContDiffAt ℂ ∞ D z := (overlap_analytic j i q z (hs hz)).deriv.contDiffAt
    exact h.restrict_scalars ℝ
  have hw (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ (fun w => (D w)⁻¹ * conj (D w)) z :=
    ((hD z hz).inv (hn z hz)).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (hD z hz))
  apply ((reparametrize T hU hs hi hd hd' hf).mul hU hw).congr hU
  intro n z hz
  have h := (η n).law i q ((j.e i).symm z)
    ((j.e i).map_target (hs hz).1) (hs hz).2
  rw [CurveAtlas.jac,(j.e i).right_inv (hs hz).1] at h
  change D z * (η n).v i z = conj (D z) * (η n).v q (T z) at h
  change (D z)⁻¹ * conj (D z) * (η n).v q (T z) = _
  rw [mul_assoc,← h,inv_mul_cancel_left₀ (hn z hz)]

theorem from_beltrami_windows (i : α → ι) {W : α → Set ℂ}
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (η : ℕ → BeltramiRep j) (h : ∀ a, JetBound (interior (W a)) k (fun n => (η n).v (i a))) :
    ∀ q, JetBound (j.e q).target k (fun n => (η n).v q) := by
  intro q
  apply of_neighborhoods (fun n z hz => (η n).smooth q z hz)
  intro z hz
  obtain ⟨a,ha,hz'⟩ := hc ((j.e q).symm z)
  let T := overlap j q (i a)
  let U := T.source ∩ T ⁻¹' interior (W a)
  have hU : IsOpen U := T.isOpen_inter_preimage isOpen_interior
  exact ⟨U,hU,⟨⟨hz,ha⟩,hz'⟩,fun _ hy => hy.1.1,
    beltrami_change q (i a) η hU (fun _ hy => hy.1) (fun _ hy => hy.2) (h a)⟩

end OrbitDefect.CompactJet.JetBound
end ComplexFiberBundle.Geometry.HodgeVariation
end
