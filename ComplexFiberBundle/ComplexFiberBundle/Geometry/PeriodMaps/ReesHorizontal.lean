import ComplexFiberBundle.Geometry.PeriodMaps.ReesJoint
import ComplexFiberBundle.Geometry.PeriodMaps.ReesTransitions

/-!
The normalized logarithm of a horizontal line is a - δh/t when dhᵢ = αᵢ
and αⱼ - αᵢ = t daᵢⱼ. Thus at zero the filtration component of the
numerator is the negative of the class of δh. The equation for a horizontal
lift contributes a second minus sign.
-/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}



def signed (z : Pair k) : Pair k := (-z.1,z.2)

theorem signed_signed (z : Pair k) : signed (signed z) = z := by simp [signed]
theorem signed_neg (z : Pair k) : signed (-z) = - signed z := by simp [signed]

theorem signed_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → Pair k} {x : E} (hu : DifferentiableAt ℂ u x) :
    DifferentiableAt ℂ (signed ∘ u) x :=
  hu.fst.neg.prodMk hu.snd

variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}
    (c : Frame E A) {x : E} {z w : E → Pair k}

/-- Relative to the reference section z, a vertical correction Y gives
isomonodromy when the derivative of the flat coordinates is zero for the
scaled base vector tξ. The change induced by Y is the linear coordinate
map itself. -/
def Horizontal (z : E → Pair k) (x ξ : E) (t : ℂ) (Y : Pair k) : Prop :=
  fderiv ℂ (localDR c t (signed ∘ z)) x (t • ξ) + decode (c.loc x) t (signed Y) = 0

def horizontalLift (z : E → Pair k) (x ξ : E) (t : ℂ) : Pair k :=
  -signed (extension c (signed ∘ z) x ξ t)

theorem horizontal_iff (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) {t : ℂ} (ht : t ≠ 0) (Y : Pair k) :
    Horizontal c z x ξ t Y ↔ Y = horizontalLift c z x ξ t := by
  rw [Horizontal,map_smul,add_comm,add_eq_zero_iff_eq_neg,horizontalLift,
    ← extension_nonzero c hx (signed_diff hz) ξ ht,scaledGM]
  constructor
  · intro h
    have e := congrArg (encode (c.loc x) t) h
    rw [encode_decode _ ht,map_neg] at e
    rw [← signed_signed Y,e,signed_neg]
  · intro e
    rw [e,signed_neg,signed_signed,map_neg,decode_encode _ ht]

theorem central_lift (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x) (ξ : E) :
    horizontalLift c z x ξ 0 = (0,c.ks x (z x).1 ξ) := by
  rw [horizontalLift,extension_zero c hx (signed_diff hz)]
  simp [signed, Frame.ks_apply]

theorem lift_hol (z : E → Pair k) (x ξ : E) (t : ℂ) :
    DifferentiableAt ℂ (horizontalLift c z x ξ) t :=
  (signed_diff (extension_hol c (signed ∘ z) x ξ t)).neg

/-- A continuous extension is forced by the horizontal lift condition off zero,
including its two components at t = 0. -/
theorem unique_lift (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) (Y : ℂ → Pair k) (hY : ContinuousAt Y 0)
    (h : ∀ t : ℂ, t ≠ 0 → Horizontal c z x ξ t (Y t)) :
    Y = horizontalLift c z x ξ := by
  have he (t : ℂ) (ht : t ≠ 0) := (horizontal_iff c hx hz ξ ht (Y t)).mp (h t ht)
  funext t
  by_cases ht : t = 0
  · subst t
    apply tendsto_nhds_unique (hY.tendsto.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    exact ((lift_hol c z x ξ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with u hu using (he u hu).symm)
  · exact he t ht

theorem lift_shift (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (hw : DifferentiableAt ℂ w x) (t : ℂ) (n : ZVec k)
    (h : ∀ᶠ y in 𝓝 x, signed (w y) = signed (z y) + translation (c.loc y) t n) (ξ : E) :
    horizontalLift c w x ξ t = horizontalLift c z x ξ t := by
  rw [horizontalLift,horizontalLift,extension_shift c hx (signed_diff hz) (signed_diff hw) t n h]

def matrix (x : E) (w : Pair k) (ξ : E) (t : ℂ) : Pair k :=
  -signed (coeff c x (signed w) ξ t)

theorem matrix_hol [FiniteDimensional ℂ E] (v : Args E k)
    (hv : v.1.1 ∈ c.base.target) :
    DifferentiableAt ℂ (fun u : Args E k => matrix c u.1.1 u.1.2 u.2.1 u.2.2) v := by
  have h : DifferentiableAt ℂ (fun u : Args E k => u) v := differentiableAt_id
  have hg : DifferentiableAt ℂ (fun u : Args E k => ((u.1.1,signed u.1.2),u.2)) v :=
    (h.fst.fst.prodMk (signed_diff h.fst.snd)).prodMk h.snd
  exact (signed_diff ((coeff_hol c ((v.1.1,signed v.1.2),v.2) hv).comp v hg)).neg

theorem constant_lift (hx : x ∈ c.base.target) (w : Pair k) (ξ : E) (t : ℂ) :
    horizontalLift c (fun _ => w) x ξ t = matrix c x w ξ t := by
  have h := leibniz c hx (differentiableAt_const (signed w)) ξ t
  rw [fderiv_const_apply,zero_apply,smul_zero,add_zero] at h
  exact congrArg (fun a => -signed a) h

theorem exists_unique_horizontal (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) : ∃! Y : ℂ → Pair k,
      (∀ t, DifferentiableAt ℂ Y t) ∧
      (∀ t : ℂ, t ≠ 0 → Horizontal c z x ξ t (Y t)) ∧
      Y 0 = (0,c.ks x (z x).1 ξ) := by
  exact ⟨horizontalLift c z x ξ,⟨lift_hol c z x ξ,
    fun _ ht => (horizontal_iff c hx hz ξ ht _).mpr rfl,central_lift c hx hz ξ⟩,
    fun Y h => unique_lift c hx hz ξ Y (h.1 0).continuousAt h.2.1⟩

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
