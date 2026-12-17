import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRefinement
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
variable {S κ : Type*} [TopologicalSpace S]

/-- On a compact core, every sufficiently small disk centered in the
core lies in one member of an open family of domains. The member can
depend on the center, and the conclusion is uniform near the given
parameter. -/
theorem disk_cover_tail {Q : Type*} [TopologicalSpace Q]
    {K : Set ℂ} (hK : IsCompact K) (a : Q)
    (U : ℂ → Set (ℂ × Q)) (ho : ∀ z, IsOpen (U z))
    (hc : ∀ z ∈ K, (z,a) ∈ U z) :
    ∀ᶠ p : ℕ × Q in atTop ×ˢ 𝓝 a, ∀ z ∈ K, ∃ c : ℂ,
      ∀ w ∈ ball z ((p.1 : ℝ) + 1)⁻¹, (w,p.2) ∈ U c := by
  classical
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have loc (z : K) : ∃ V : Set ℂ, IsOpen V ∧ z.val ∈ V ∧
      ∀ᶠ p : ℕ × Q in atTop ×ˢ 𝓝 a, ∀ y ∈ V, ∀ w ∈ ball y ((p.1 : ℝ) + 1)⁻¹,
        (w,p.2) ∈ U z.val := by
    have h := (ho z).mem_nhds (hc z z.property)
    rw [nhds_prod_eq] at h
    obtain ⟨B,hB,W,hW,hsub⟩ := mem_prod_iff.mp h
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨ball z.val (δ/2),isOpen_ball,mem_ball_self (half_pos hδ),?_⟩
    filter_upwards [tendsto_fst.eventually (hr.eventually (gt_mem_nhds (half_pos hδ))),
      tendsto_snd.eventually (show ∀ᶠ t in 𝓝 a, t ∈ W from hW)] with p hp ht
    intro y hy w hw
    refine hsub ⟨hs (mem_ball.mpr ?_),ht⟩
    exact (dist_triangle _ y _).trans_lt
      ((add_lt_add ((mem_ball.mp hw).trans hp) (mem_ball.mp hy)).trans_eq (add_halves δ))
  choose V hV hz hloc using loc
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hV
    (fun z h => mem_iUnion.mpr ⟨⟨z,h⟩,hz ⟨z,h⟩⟩)
  have he : ∀ᶠ p : ℕ × Q in atTop ×ˢ 𝓝 a, ∀ i ∈ (s : Set K),
      ∀ y ∈ V i, ∀ w ∈ ball y ((p.1 : ℝ) + 1)⁻¹, (w,p.2) ∈ U i.val :=
    (eventually_all_finite s.finite_toSet).mpr fun i _ => hloc i
  filter_upwards [he] with p hp
  intro y hy
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs hy)
  exact ⟨i,hp i hi y h⟩

/-- One sequence of refinements, independent of the parameter space
and of the particular frame domains. -/
theorem fixed_disk_refinements [CompactSpace S] (j : CurveAtlas S κ) :
    ∃ l : ℕ → CurveAtlas S (κ × ℂ), (∀ n, Refines j (l n) Prod.fst) ∧
      ∀ (Q : Type) [TopologicalSpace Q] (a : Q) (U : κ → ℂ → Set (ℂ × Q)),
        (∀ i z, IsOpen (U i z)) →
        (∀ i z, z ∈ (j.e i).target → (z,a) ∈ U i z) →
        ∀ᶠ p : ℕ × Q in atTop ×ˢ 𝓝 a, ∀ i : κ × ℂ, ∃ z,
          ∀ w ∈ ((l p.1).e i).target, (w,p.2) ∈ U i.1 z := by
  classical
  choose b hb using j.cover
  have hr (x : S) : ∃ r : ℝ, 0 < r ∧ closedBall (j.e (b x) x) r ⊆ (j.e (b x)).target :=
    nhds_basis_closedBall.mem_iff.mp
      ((j.e (b x)).open_target.mem_nhds ((j.e (b x)).map_source (hb x)))
  choose r hpos hsub using hr
  let K (x : S) := closedBall (j.e (b x) x) (r x)
  let V (x : S) := (j.e (b x)).source ∩ j.e (b x) ⁻¹' K x
  have hv (x : S) (_ : x ∈ (univ : Set S)) : V x ∈ 𝓝 x :=
    inter_mem ((j.e (b x)).open_source.mem_nhds (hb x))
      (((j.e (b x)).continuousAt (hb x)).preimage_mem_nhds (closedBall_mem_nhds _ (hpos x)))
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover V hv
  let D (n : ℕ) (i : κ × ℂ) :=
    {w : ℂ | ∃ k : ↥s, b k = i.1 ∧ i.2 ∈ K k ∧ w ∈ ball i.2 ((n : ℝ) + 1)⁻¹}
  have hd (n : ℕ) (i : κ × ℂ) : IsOpen (D n i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨k,hk,hz,hw'⟩ := hw
    exact mem_of_superset (isOpen_ball.mem_nhds hw') fun y hy => ⟨k,hk,hz,hy⟩
  let C (n : ℕ) (i : κ × ℂ) := ((j.e i.1).symm.restrOpen (D n i) (hd n i)).symm
  have cov (n : ℕ) (x : S) : ∃ i, x ∈ (C n i).source := by
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    refine ⟨(b y,j.e (b y) x),hx.1,⟨y,hy⟩,rfl,hx.2,?_⟩
    exact mem_ball_self (by positivity)
  let l (n : ℕ) : CurveAtlas S (κ × ℂ) := ⟨C n,cov n,
    fun i k x hi hk => j.compatible i.1 k.1 x hi.1 hk.1⟩
  refine ⟨l,fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ _ h => h.1,fun _ _ h => h.1⟩,?_⟩
  intro Q _ a U ho hc
  have hu : ∀ᶠ p : ℕ × Q in atTop ×ˢ 𝓝 a, ∀ k : ↥s, ∀ z ∈ K k,
      ∃ c, ∀ w ∈ ball z ((p.1 : ℝ) + 1)⁻¹, (w,p.2) ∈ U (b k) c :=
    eventually_all.mpr fun k => disk_cover_tail (isCompact_closedBall _ _) a
      (U (b k)) (ho (b k)) (fun z hz => hc _ z (hsub k hz))
  filter_upwards [hu] with p hp
  intro i
  by_cases h : ∃ k : ↥s, b k = i.1 ∧ i.2 ∈ K k
  · obtain ⟨k,hk,hz⟩ := h
    obtain ⟨c,hc⟩ := hp k _ hz
    rw [hk] at hc
    refine ⟨c,fun w hw => hc _ ?_⟩
    obtain ⟨_,_,_,hw'⟩ := hw.2
    exact hw'
  · refine ⟨0,?_⟩
    intro w hw
    obtain ⟨k,hk,hz,_⟩ := hw.2
    exact (h ⟨k,hk,hz⟩).elim

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
