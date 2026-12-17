import Mathlib

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem planarEquicontinuous {U : Set ℂ} (ho : IsOpen U)
    {f : ℕ → ℂ → E} {M : ℝ}
    (h : ∀ m, ∀ y ∈ U, DifferentiableAt ℂ (f m) y ∧ ‖f m y‖ ≤ M)
    {x : ℂ} (hx : x ∈ U) : EquicontinuousAt f x := by
  obtain ⟨R,hR,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hsub (z : ℂ) (hz : z ∈ closedBall x r) : closedBall z r ⊆ U := by
    intro w hw
    exact hB (mem_closedBall.mpr ((dist_triangle w z x).trans
      ((add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)).trans_eq (add_halves R))))
  have hbound (m : ℕ) (z : ℂ) (hz : z ∈ closedBall x r) : ‖deriv (f m) z‖ ≤ M / r := by
    rw [← Complex.cderiv_eq_deriv ho (fun w hw => (h m w hw).1.differentiableWithinAt)
      hr (hsub z hz)]
    exact Complex.norm_cderiv_le hr (fun w hw => (h m w (hsub z hz (sphere_subset_closedBall hw))).2)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have ht : Tendsto (fun y => M / r * dist x y) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self,mul_zero,id_eq] using
      (tendsto_const_nhds (x := M / r)).mul ((tendsto_const_nhds (x := x)).dist (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id))
  filter_upwards [ht.eventually (gt_mem_nhds hε),closedBall_mem_nhds x hr] with y hy hy'
  intro m
  have hxy : dist (f m x) (f m y) ≤ M / r * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h m z (hsub z hz (mem_closedBall_self hr.le))).1) (hbound m)
      hy' (mem_closedBall_self hr.le)
  exact hxy.trans_lt hy

/-- Vector-valued Montel extraction on a compact core, requiring the
holomorphy and bound only on an eventual tail of the sequence. -/
theorem planarMontel {U K : Set ℂ} (ho : IsOpen U) (hK : IsCompact K)
    (sub : K ⊆ U) {f : ℕ → ℂ → E} {M : ℝ}
    (h : ∀ᶠ m in atTop, ∀ y ∈ U, DifferentiableAt ℂ (f m) y ∧ ‖f m y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℂ → E, TendstoUniformlyOn (fun m => f (φ m)) u atTop K := by
  classical
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have htail (m : ℕ) := hN (N + m) (Nat.le_add_right N m)
  have hcont (m : ℕ) : Continuous (fun x : ↥K => f (N + m) x.val) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (htail m x (sub x.property)).1.continuousAt.comp continuous_subtype_val.continuousAt
  let b (m : ℕ) : BoundedContinuousFunction ↥K E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : ↥K => f (N + m) x.val,hcont m⟩
  let A := Set.range b
  have hequi : Equicontinuous ((↑) : ↥A → ↥K → E) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have he := planarEquicontinuous (f := fun m => f (N + m)) ho htail (sub x.property)
    have ht : Tendsto (fun y : ↥K => y.val) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [ht.eventually (Metric.equicontinuousAt_iff_right.mp he ε hε)] with y hy
    rintro ⟨g,m,rfl⟩
    exact hy m
  have hc : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) M)
      (isCompact_closedBall _ _) A ?_ hequi
    intro g x hg
    obtain ⟨m,rfl⟩ := hg
    rw [mem_closedBall,dist_zero_right]
    exact (htail m x (sub x.property)).2
  have hbc (m : ℕ) : b m ∈ closure A := subset_closure (Set.mem_range_self m)
  obtain ⟨v,_,ψ,hψ,hv⟩ := hc.tendsto_subseq hbc
  let u (x : ℂ) := if hx : x ∈ K then v ⟨x,hx⟩ else 0
  refine ⟨fun m => N + ψ m, fun _ _ hij => Nat.add_lt_add_left (hψ hij) _,u,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with m hm
  intro y hy
  have hd : dist (b (ψ m) ⟨y,hy⟩) (v ⟨y,hy⟩) ≤ dist (b (ψ m)) v :=
    BoundedContinuousFunction.dist_coe_le_dist (⟨y,hy⟩ : ↥K)
  have ht : dist (f (N + ψ m) y) (v ⟨y,hy⟩) < ε := hd.trans_lt hm
  simpa only [u,dite_eq_left hy,dist_comm] using ht

/-- Simultaneous extraction over a finite set of compact cores. -/
theorem simultaneousMontel {I : Type*} [Finite I] {K : I → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) {f : ℕ → I → ℂ → E}
    (h : ∀ i, ∃ U : Set ℂ, IsOpen U ∧ K i ⊆ U ∧ ∃ M : ℝ,
      ∀ᶠ m in atTop, ∀ z ∈ U, DifferentiableAt ℂ (f m i) z ∧ ‖f m i z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : I → ℂ → E, ∀ i,
      TendstoUniformlyOn (fun m => f (φ m) i) (u i) atTop (K i) := by
  classical
  let := Fintype.ofFinite I
  have hex (s : Finset I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ v : ℂ → E,
      TendstoUniformlyOn (fun m => f (φ m) i) v atTop (K i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨φ,hφ,hold⟩ := ih
      obtain ⟨U,ho,hs,M,hm⟩ := h i
      obtain ⟨ψ,hψ,v,hlim⟩ := planarMontel
        (f := fun m => f (φ m) i) (M := M) ho (hK i) hs (hφ.tendsto_atTop.eventually hm)
      refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hks
      · subst k
        exact ⟨v,hlim⟩
      · obtain ⟨w,hconv⟩ := hold k hks
        refine ⟨w,?_⟩
        rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
        intro ε hε
        exact hψ.tendsto_atTop.eventually (hconv ε hε)
  obtain ⟨φ,hφ,hall⟩ := hex Finset.univ
  choose u hu using fun i => hall i (Finset.mem_univ i)
  exact ⟨φ,hφ,u,hu⟩

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
