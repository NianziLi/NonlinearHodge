import ComplexFiberBundle.Geometry.HodgeVariation.DiskSection

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine

/-- The product with a vanishing analytic denominator extends across
the puncture with nonzero value. -/
def PoleAt (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ a b : ℂ → ℂ, AnalyticAt ℂ a z ∧ a z ≠ 0 ∧ AnalyticAt ℂ b z ∧ b z = 0 ∧
    ∀ᶠ t in 𝓝 z, t ≠ z → b t * f t = a t

def LocalForms (B : HolLine X ι) (f : ι → X → ℂ) (S : Set X) : Prop :=
  (∀ i j x, x ∈ B.U i → x ∈ B.U j → f i x = B.g i j x * f j x) ∧
  (∀ i x, x ∈ B.U i → AnalyticAt ℂ (f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ∨
    x ∈ S ∧ PoleAt (f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) ∧
  ∃ i x, x ∈ B.U i ∧ PoleAt (f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

namespace Framed.Data
variable {B : HolLine X ι} {n : ℕ} [T2Space X] {A : Framed B n} (M : Data A)

theorem local_germ (i : ι) {j : Index n} {x : X} (hi : x ∈ B.U i)
    (hj : x ∈ (A.D.d j).inner (1/4)) :
    let e := chartAt ℂ x
    ∀ᶠ z in 𝓝 (e x), M.f i (e.symm z) =
      B.g i (A.b j) (e.symm z) * M.value j (A.D.e j (e.symm z)) := by
  let e := chartAt ℂ x
  have hm := mem_chart_source ℂ x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hm] using (e.continuousAt_symm (e.map_source hm)).tendsto
  filter_upwards [ht.eventually ((B.op i).mem_nhds hi),
      ht.eventually (((A.D.d j).open_inner _).mem_nhds hj)] with z hz hz'
  exact M.local_value i hz hz'

theorem local_analytic (i : ι) {j : Index n} {x : X} (hi : x ∈ B.U i)
    (hj : x ∈ (A.D.d j).inner (1/4)) (ha : AnalyticAt ℂ (M.value j) (A.D.e j x)) :
    AnalyticAt ℂ (M.f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  let e := chartAt ℂ x
  let w := A.D.e j ∘ e.symm
  have he : w (e x) = A.D.e j x := congrArg (A.D.e j) (e.left_inv (mem_chart_source ℂ x))
  have hh : AnalyticAt ℂ (M.value j) (w (e x)) := by rwa [he]
  have hw : AnalyticAt ℂ w (e x) := (A.D.d j).forward x hj.1
  apply ((B.hol i (A.b j) x hi (in_triv A hj)).mul (hh.comp hw)).congr
  exact (M.local_germ i hi hj).mono fun _ hz => hz.symm

theorem local_pole (i : ι) {x : X} (hi : x ∈ B.U i)
    (hj : x ∈ (A.D.d none).inner (1/4)) {q : Pole}
    (hq : q ∈ M.s) (he : A.D.e none x = q.val) (hc : M.c q ≠ 0) :
    PoleAt (M.f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  let e := chartAt ℂ x
  let v := A.D.e none
  let w := v ∘ e.symm
  let g := B.g i (A.b none) ∘ e.symm
  have hm : x ∈ e.source := mem_chart_source ℂ x
  have hw : AnalyticAt ℂ w (e x) := (A.D.d none).forward x hj.1
  have he' : w (e x) = q.val := (congrArg v (e.left_inv hm)).trans he
  have hg : AnalyticAt ℂ g (e x) := B.hol i _ x hi (in_triv A hj)
  have hn : g (e x) ≠ 0 := by
    unfold g
    rw [Function.comp_apply,e.left_inv hm]
    exact B.nonzero _ _ _ hi (in_triv A hj)
  obtain ⟨a,ha,ht⟩ := M.split_at hq
  have ha' : AnalyticAt ℂ a (w (e x)) := by rwa [he']
  let b := fun z => w z - q.val
  have hb : AnalyticAt ℂ b (e x) := hw.sub analyticAt_const
  have h0 : b (e x) = 0 := sub_eq_zero.mpr he'
  refine ⟨fun z => g z * (M.c q + b z * a (w z)), b,
    hg.mul (analyticAt_const.add (hb.mul (ha'.comp hw))),?_,hb,h0,?_⟩
  · change g (e x) * (M.c q + b (e x) * a (w (e x))) ≠ 0
    rw [h0,zero_mul,add_zero]
    exact mul_ne_zero hn hc
  have hmem : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ v.source := by
    apply (e.continuousAt_symm (e.map_source hm)).preimage_mem_nhds
    rw [e.left_inv hm]
    exact v.open_source.mem_nhds hj.1
  filter_upwards [M.local_germ i hi hj,hmem,e.open_target.mem_nhds (e.map_source hm)]
    with z hz hs hv
  intro hne
  have hb' : b z ≠ 0 := by
    intro h
    have he'' : v (e.symm z) = v x := (sub_eq_zero.mp h).trans he.symm
    exact hne ((e.right_inv hv).symm.trans (congrArg e (v.injOn hs hj.1 he'')))
  change b z * M.f i (e.symm z) = _
  rw [hz]
  change b z * (g z * M.value none (w z)) = _
  rw [ht]
  change b z * (g z * (M.c q * (b z)⁻¹ + a (w z))) = _
  field_simp

theorem local_forms : ∃ S : Set X, S.Finite ∧ B.LocalForms M.f S := by
  let v := A.D.e none
  let S := (fun q : Pole => v.symm q.val) '' (M.s : Set Pole)
  refine ⟨S,M.s.finite_toSet.image _,M.law,?_,?_⟩
  · intro i x hi
    obtain ⟨j,hj⟩ := A.D.cover x
    have hz : A.D.e j x ∈ ball (0:ℂ) 1 :=
      ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hj.2
    rcases M.analytic_or_pole j hz with ha | ⟨rfl,q,hq,he,hc⟩
    · exact Or.inl (M.local_analytic i hi hj ha)
    · refine Or.inr ⟨⟨q,hq,?_⟩,M.local_pole i hi hj hq he hc⟩
      exact (congrArg v.symm he.symm).trans (v.left_inv hj.1)
  · obtain ⟨q,hq,hc⟩ := M.active
    have ht : q.val ∈ v.target := A.D.domain none
      (ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1) q.property))
    have hx : v.symm q.val ∈ (A.D.d none).inner (1/4) := by
      refine ⟨v.map_target ht,?_⟩
      change v (v.symm q.val) ∈ ball (0:ℂ) (1/4)
      rw [v.right_inv ht]
      exact ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4) q.property
    exact ⟨_,_,in_triv A hx,M.local_pole _ (in_triv A hx) hx hq (v.right_inv ht) hc⟩

end Framed.Data
end HolLine
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
