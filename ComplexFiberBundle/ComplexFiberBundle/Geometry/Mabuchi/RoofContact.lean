import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeDerivative
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open MeasureTheory

/-- The smooth Kähler obstacles used to define the rooftop. -/
def Below (Ω : Forms n Y) (u v w : Y → ℝ) : Prop :=
  Endpoint Ω w ∧ ∀ y, w y ≤ u y ∧ w y ≤ v y

def rooftop (Ω : Forms n Y) (u v : Y → ℝ) (y : Y) : ℝ :=
  sSup {r | ∃ w, Below Ω u v w ∧ w y = r}

theorem Endpoint.shift (hu : Endpoint Ω u) (b : ℝ) :
    Endpoint Ω (fun y => u y + b) := by
  obtain ⟨A,hA,he⟩ := hu.positive
  refine ⟨hu.base,⟨hu.smooth.1.add continuous_const,fun c =>
    (hu.smooth.2 c).add contDiffOn_const⟩,A,hA,?_⟩
  intro c z hz x y
  have h := affine_hess (u ∘ c.param) ((hu.smooth.2 c).contDiffAt
    (c.openDom.mem_nhds hz)) 0 b
  simp only [zero_apply,zero_add] at h
  rw [he c z hz]
  unfold ddc
  change Ω c z x y + _ = Ω c z x y +
    (fderiv ℝ (fderiv ℝ (fun p => (u ∘ c.param) p + b)) z y (Complex.I • x) -
     fderiv ℝ (fderiv ℝ (fun p => (u ∘ c.param) p + b)) z x (Complex.I • y))/2
  rw [h]

theorem Below.le_rooftop {w : Y → ℝ} (hw : Below Ω u v w) (y : Y) :
    w y ≤ rooftop Ω u v y := by
  refine le_csSup ⟨u y,?_⟩ ⟨_,hw,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (ha.2 y).1

variable [CompactSpace Y]

theorem below_nonempty (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ w, Below Ω u v w := by
  obtain ⟨M,hm,h⟩ := endpoint_bound hu hv
  exact ⟨_,hu.shift (-M),fun y => ⟨by linarith,by linarith [(abs_le.mp (h y)).2]⟩⟩

theorem rooftop_le (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    rooftop Ω u v y ≤ min (u y) (v y) := by
  obtain ⟨w,hw⟩ := below_nonempty hu hv
  refine csSup_le (show {r | ∃ w, Below Ω u v w ∧ w y = r}.Nonempty from ⟨_,w,hw,rfl⟩) ?_
  rintro _ ⟨a,ha,rfl⟩
  exact le_min (ha.2 y).1 (ha.2 y).2

theorem rooftop_lowerSemicontinuous (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    LowerSemicontinuous (rooftop Ω u v) := by
  intro y r hr
  obtain ⟨w,hw⟩ := below_nonempty hu hv
  have ne : {r | ∃ w, Below Ω u v w ∧ w y = r}.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨_,⟨a,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne hr
  filter_upwards [(ha.1.smooth.1.tendsto y).eventually (Ioi_mem_nhds h)] with z hz
  exact lt_of_lt_of_le hz (ha.le_rooftop z)

/-- Each common lower obstacle produces an affine competitor. This
inequality suffices for the direction needed in the endpoint argument. -/
theorem rooftop_le_envelope (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    rooftop Ω u (fun y => v y - r) y + r*t ≤ envelope Ω u v t y := by
  let q := fun y => v y - r
  have hq : Endpoint Ω q := hv.shift (-r)
  obtain ⟨w,hw⟩ := below_nonempty hu hq
  apply (le_sub_iff_add_le).mp
  refine csSup_le (show {s | ∃ w, Below Ω u q w ∧ w y = s}.Nonempty from ⟨_,w,hw,rfl⟩) ?_
  rintro _ ⟨a,ha,rfl⟩
  have he := ha.1.affine r 0 u v (fun z => by simpa using (ha.2 z).1)
    (fun z => by simpa using (le_sub_iff_add_le.mp (ha.2 z).2))
  exact le_sub_iff_add_le.mpr (by simpa using he.le_envelope ht y)

theorem initial_contact (hu : Endpoint Ω u) (hv : Endpoint Ω v) (r : ℝ) :
    {y | rooftop Ω u (fun z => v z - r) y = u y} ⊆ {y | r ≤ startSpeed Ω u v y} := by
  intro y hy
  have h : rooftop Ω u (fun z => v z - r) y = u y := hy
  change r ≤ startSpeed Ω u v y
  unfold startSpeed
  apply le_csInf ((nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)).image _)
  rintro _ ⟨t,ht,rfl⟩
  rw [slope_def_field,sub_zero,envelope_start hu hv,le_div_iff₀ ht.1]
  linarith [rooftop_le_envelope hu hv r (Ioo_subset_Icc_self ht) y]

theorem final_contact (hu : Endpoint Ω u) (hv : Endpoint Ω v) (r : ℝ) :
    {y | rooftop Ω u (fun z => v z - r) y = v y - r} ⊆ {y | finishSpeed Ω u v y ≤ r} := by
  intro y hy
  have h : rooftop Ω u (fun z => v z - r) y = v y - r := hy
  change finishSpeed Ω u v y ≤ r
  unfold finishSpeed
  apply csSup_le ((nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)).image _)
  rintro _ ⟨t,ht,rfl⟩
  rw [slope_comm,slope_def_field,envelope_finish hu hv,div_le_iff₀ (sub_pos.mpr ht.2)]
  linarith [rooftop_le_envelope hu hv r (Ioo_subset_Icc_self ht) y]

section Tails
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f g : X → ℝ} {M : ℝ}

private theorem tail_integrable (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (M : ℝ) :
    IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioc 0 M) volume := by
  have h : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) :=
    fun _ _ h => measureReal_mono (fun _ hx => le_trans h hx)
  exact (AntitoneOn.integrableOn_isCompact isCompact_Icc
    (h.antitoneOn (s := Icc (0:ℝ) M))).mono_set Ioc_subset_Icc_self

/-- Compare integrals across different measures of equal mass using
a one-sided bound for the two complementary distribution functions. -/
theorem integral_le_of_mass (hf : Integrable f μ) (hg : Integrable g ν)
    (mg : Measurable g) (he : μ.real univ = ν.real univ)
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M)
    (h : ∀ᵐ r : ℝ, μ.real univ ≤ μ.real {x | r ≤ f x} + ν.real {x | g x ≤ r}) :
    (∫ x, g x ∂ν) ≤ ∫ x, f x ∂μ := by
  have shift (a : X → ℝ) (m : Measure X) [IsFiniteMeasure m]
      (ha : Integrable a m) (hb : ∀ x, |a x| ≤ M) :
      (∫ x, a x ∂m) + m.real univ * M =
        ∫ t in Ioc 0 (2*M), m.real {x | t ≤ a x + M} := by
    have hi : Integrable (fun x => a x + M) m := ha.add (integrable_const M)
    have h₁ : (0 : X → ℝ) ≤ᵐ[m] (fun x => a x + M) :=
      Eventually.of_forall fun x => by change 0 ≤ a x + M; linarith [(abs_le.mp (hb x)).1]
    have h₂ : (fun x => a x + M) ≤ᵐ[m] (fun _ => 2*M) :=
      Eventually.of_forall fun x => by linarith [(abs_le.mp (hb x)).2]
    rw [← hi.integral_eq_integral_Ioc_meas_le h₁ h₂,integral_add ha (integrable_const M),
      integral_const,smul_eq_mul]
  apply (add_le_add_iff_right (μ.real univ * M)).mp
  conv_lhs => rw [he]
  rw [shift g ν hg hgM,shift f μ hf hfM]
  apply setIntegral_mono_ae (tail_integrable ν (fun x => g x + M) _)
    (tail_integrable μ (fun x => f x + M) _)
  have h' := (measurePreserving_add_right (volume : Measure ℝ) (-M)).quasiMeasurePreserving.ae h
  filter_upwards [h',meas_le_ae_eq_meas_lt ν (volume : Measure ℝ) (fun x => g x + M)] with t ht ha
  have ht' : ν.real univ ≤ μ.real {x | t + -M ≤ f x} + ν.real {x | g x ≤ t + -M} :=
    he ▸ ht
  have ce : ν.real {x | g x ≤ t + -M} + ν.real {x | t < g x + M} = ν.real univ := by
    have eq : {x | g x ≤ t + -M}ᶜ = {x | t < g x + M} := by
      ext x
      simp only [mem_compl_iff,mem_ofPred_eq,not_le]
      constructor <;> intro h' <;> linarith
    rw [← eq,measureReal_add_measureReal_compl (measurableSet_le mg measurable_const)]
  have ae' : ν.real {x | t ≤ g x + M} = ν.real {x | t < g x + M} := congrArg ENNReal.toReal ha
  have eq : {x | t + -M ≤ f x} = {x | t ≤ f x + M} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h' <;> linarith
  rw [eq] at ht'
  change ν.real {x | t ≤ g x + M} ≤ μ.real {x | t ≤ f x + M}
  linarith

end Tails

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem speeds_of_rooftop (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : μ.real univ = ν.real univ)
    (h : ∀ᵐ r : ℝ, μ.real univ ≤
      μ.real {y | rooftop Ω u (fun z => v z - r) y = u y} +
      ν.real {y | rooftop Ω u (fun z => v z - r) y = v y - r}) :
    (∫ y, finishSpeed Ω u v y ∂ν) ≤ ∫ y, startSpeed Ω u v y ∂μ := by
  obtain ⟨_,_,hm⟩ := speeds_uniform hu hv
  apply integral_le_of_mass (start_integrable hu hv μ) (finish_integrable hu hv ν)
    (finish_measurable hu hv) he (fun y => (hm y).1) (fun y => (hm y).2)
  filter_upwards [h] with r hr
  exact hr.trans (add_le_add (measureReal_mono (initial_contact hu hv r))
    (measureReal_mono (final_contact hu hv r)))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
