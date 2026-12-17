import ComplexFiberBundle.Geometry.HodgeVariation.HolLine

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine

/-- Choose a large chart whose closed unit disk is in the specified open set. -/
theorem small_disk (h : ComplexAtlas X) (x : X) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ a : LargeCoordinate X, x ∈ a.inner (1/4) ∧ a.core 1 ⊆ V := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hn' : c.symm ⁻¹' V ∈ 𝓝 (c x) := by
    apply (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds
    rwa [c.left_inv hx]
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds (c.map_source hx)) hn')
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ := (Homeomorph.subRight (c x)).trans (Homeomorph.mulRight₀ (r:ℂ)⁻¹ (inv_ne_zero hn))
  let e := c.transHomeomorph φ
  have hf (z : ℂ) : φ.symm z = z * (r:ℂ) + c x := by
    change z * ((r:ℂ)⁻¹)⁻¹ + c x = _
    rw [inv_inv]
  have hl' (z : ℂ) (hz : z ∈ closedBall 0 2) :
      φ.symm z ∈ c.target ∩ c.symm ⁻¹' V := by
    rw [hf]
    apply hsub
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hr.le).trans
      (by unfold r;linarith)
  have hl : closedBall (0:ℂ) 2 ⊆ e.target := fun z hz => (hl' z hz).1
  have forward (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    ((h y x y (mem_chart_source ℂ y) hy).sub analyticAt_const).mul analyticAt_const
  have inverse (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (chartAt ℂ y ∘ e.symm) (e y) := by
    have ht : AnalyticAt ℂ φ.symm (e y) := by
      rw [show ⇑φ.symm = (fun z => z * (r:ℂ) + c x) from funext hf]
      exact (analyticAt_id.mul analyticAt_const).add analyticAt_const
    have hg := h x y y hy (mem_chart_source ℂ y)
    have heq : c y = φ.symm (e y) := (φ.symm_apply_apply (c y)).symm
    rw [show chartAt ℂ x y = φ.symm (e y) from heq] at hg
    exact hg.comp ht
  refine ⟨⟨e,hl,forward,inverse⟩,⟨hx,?_⟩,?_⟩
  · change (c x-c x) * (r:ℂ)⁻¹ ∈ ball 0 (1/4)
    simp
  · intro y hy
    have hm : e.symm (e y) ∈ V := (hl' (e y)
      (closedBall_subset_closedBall (show (1:ℝ) ≤ 2 by norm_num) hy.2)).2
    rwa [e.left_inv hy.1] at hm

structure Framed (B : HolLine X ι) (n : ℕ) where
  D : CurveDisks X (Option (Fin n))
  b : Option (Fin n) → ι
  inside : ∀ i, (D.d i).core 1 ⊆ B.U (b i)
  away : ∀ i x, x ∈ (D.d (some i)).core 1 → x ∉ (D.d none).core (1/8)

variable (B : HolLine X ι)

theorem framed [CompactSpace X] [T2Space X] [Nonempty X] (h : ComplexAtlas X) :
    ∃ n, Nonempty (Framed B n) := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨j,hj⟩ := B.cover x
  obtain ⟨a,_,ha⟩ := small_disk h x ((B.op j).mem_nhds hj)
  let K := (a.inner (1/4))ᶜ
  have hk : IsCompact K := (a.open_inner _).isClosed_compl.isCompact
  have hc : IsOpen (a.core (1/8))ᶜ :=
    (a.compact_core (by norm_num : (1:ℝ)/8 ≤ 2)).isClosed.isOpen_compl
  choose l hl using fun z : K => B.cover z.val
  have hs (z : K) : z.val ∈ (a.core (1/8))ᶜ :=
    fun hm => z.property ⟨hm.1,closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 1/4) hm.2⟩
  choose e he hu using fun z : K => small_disk h z.val
    (inter_mem ((B.op (l z)).mem_nhds (hl z)) (hc.mem_nhds (hs z)))
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover (fun z => (e z).inner (1/4))
    (fun z => (e z).open_inner _) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,he _⟩)
  let p := Fintype.equivFin ↥s
  let C : Option (Fin (Fintype.card ↥s)) → LargeCoordinate X :=
    fun i => i.elim a (fun k => e (p.symm k).val)
  let m : Option (Fin (Fintype.card ↥s)) → ι :=
    fun i => i.elim j (fun k => l (p.symm k).val)
  refine ⟨_,⟨⟨⟨C,?_⟩,m,?_,?_⟩⟩⟩
  · intro z
    by_cases hz : z ∈ a.inner (1/4)
    · exact ⟨none,hz⟩
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs' (show z ∈ K from hz))
    refine ⟨some (p ⟨y,hy⟩),?_⟩
    simpa [C] using hy'
  · intro i
    cases i with
    | none => exact ha
    | some k => exact fun z hz => (hu (p.symm k).val hz).1
  · exact fun i z hz => (hu (p.symm i).val hz).2

variable {B} {n : ℕ}
namespace Framed
variable (A : Framed B n)

abbrev Index (n : ℕ) := Option (Fin n)

def transition (i j : Index n) (z : ℂ) :=
  B.g (A.b i) (A.b j) ((A.D.e i).symm z)

theorem left_mem {i : Index n} {z : ℂ} (hz : z ∈ Disk) :
    (A.D.e i).symm z ∈ (A.D.d i).core 1 := by
  have ht := A.D.domain i hz
  refine ⟨(A.D.e i).map_target ht,?_⟩
  change A.D.e i ((A.D.e i).symm z) ∈ Disk
  rwa [(A.D.e i).right_inv ht]

theorem right_mem {i j : Index n} {z : ℂ} (hz : z ∈ A.D.overlap i j) :
    (A.D.e i).symm z ∈ (A.D.d j).core 1 :=
  ⟨hz.2.1,closedBall_subset_closedBall (by norm_num : (3:ℝ)/4 ≤ 1) hz.2.2⟩

def atlas [T2Space X] : TrimmedAtlas (Index n) where
  K := A.D.overlap
  compact := A.D.overlap_compact
  sub := fun _ _ => inter_subset_left
  w := A.D.w
  g := A.transition
  inner := fun i j _ => A.D.overlap_inner i j
  hw := fun i j _ => A.D.overlap_w i j
  hg := fun i j z hz => B.g_in_disk (A.D.d i) _ _ (A.D.domain i hz.1)
    (A.inside i (A.left_mem hz.1)) (A.inside j (A.right_mem hz))
  triple := by
    intro i j k z hj hk
    obtain ⟨h₁,h₂,-⟩ := A.D.overlap_triple i j k hj hk
    refine ⟨h₁,h₂,?_⟩
    have he : (A.D.e j).symm (A.D.w i j z) = (A.D.e i).symm z :=
      (A.D.e j).left_inv hj.2.1
    unfold transition
    rw [he]
    exact B.cocycle _ _ _ _ (A.inside i (A.left_mem hj.1)) (A.inside j (A.right_mem hj))
      (A.inside k (A.right_mem hk))
  χ := A.D.weight
  smooth := A.D.smooth
  unity := A.D.unity
  on_support := A.D.support_source
  inner_support := A.D.support_target

end Framed
end HolLine
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
