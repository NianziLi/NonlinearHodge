import ComplexFiberBundle.Geometry.WeilCriterion.FlatCharacteristicClassIsTorsion
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.CurveScalarPartition

noncomputable section
open TopologicalSpace Set Filter Topology
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Algebra.LieGroups
namespace NonlinearHodge.PaperGeometry.Weil.CurveCover

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι : Type} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {O : ι → Opens S} {g : ι → ι → S → G}

/-- The same chart indices, domains and left transition maps as those of the input cocycle. -/
def principalCore (cov : ∀ x, ∃ i, x ∈ O i)
    (cont : ∀ i j, ContinuousOn (g i j) (O i ∩ O j))
    (law : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → g j k x * g i j x = g i k x) :
    FiberBundleCore ι S G where
  baseSet i := O i
  isOpen_baseSet i := (O i).isOpen
  indexAt x := (cov x).choose
  mem_baseSet_at x := (cov x).choose_spec
  coordChange i j x a := g i j x * a
  coordChange_self i x hx a := by
    have h : g i i x = 1 := mul_right_cancel ((law i i i x hx hx hx).trans (one_mul _).symm)
    rw [h,one_mul]
  continuousOn_coordChange i j := by
    exact ContinuousOn.mul
      ((cont i j).comp (f := Prod.fst) continuous_fst.continuousOn (fun _ h => h.1))
      continuous_snd.continuousOn
  coordChange_comp i j k x hx a := by
    rw [← mul_assoc, law i j k x hx.1.1 hx.1.2 hx.2]

variable (cov : ∀ x, ∃ i, x ∈ O i)
    (cont : ∀ i j, ContinuousOn (g i j) (O i ∩ O j))
    (law : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → g j k x * g i j x = g i k x)

theorem principalCore_changes : PrincipalChanges (principalCore cov cont law) :=
  fun _ _ _ _ a h => (mul_assoc _ a h).symm

theorem principalCore_chart (v : (principalCore cov cont law).TotalSpace)
    (i j : ι) (hi : v.1 ∈ O i) (hj : v.1 ∈ O j) :
    ((principalCore cov cont law).localTriv j v).2 =
      g i j v.1 * ((principalCore cov cont law).localTriv i v).2 :=
  ((principalCore cov cont law).coordChange_comp _ i j v.1
    ⟨⟨(cov v.1).choose_spec,hi⟩,hj⟩ v.2).symm

section Line
variable [ChartedSpace ℂ S] [Fintype ι] {change : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : Remak.CurveFrames O change) (A : LineTransitionLogs (E := ℂ) O)

open LineTransitionLogs

include cov e in
private theorem partition [T2Space S] [CompactSpace S] :
    ∃ ρ : ι → S → ℂ, (∀ i, Continuous (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ (O i : Set S)) ∧ ∀ s, ∑ i, ρ i s = 1 := by
  obtain ⟨ρ,hρ,hs,h1⟩ :=
    ComplexFiberBundle.Cohomology.SerreDuality.curveScalarPartition e cov
  refine ⟨ρ,fun i => continuous_iff_continuousAt.mpr fun s => ?_,hs,h1⟩
  obtain ⟨k,hk⟩ := cov s
  let b := e.chart k
  have h : s ∈ b.source := e.mem hk
  have hc : ContinuousAt (ρ i ∘ b.symm) (b s) :=
    (hρ k i).continuousOn.continuousAt (b.open_target.mem_nhds (b.map_source h))
  apply (hc.comp (b.continuousAt h)).congr
  filter_upwards [b.open_source.mem_nhds h] with t ht
  change ρ i (b.symm (b t)) = ρ i t
  rw [b.left_inv ht]

include cov e in
/-- Continuous additive transition functions on the cover are coboundaries. -/
theorem continuous_additive_frames [T2Space S] [CompactSpace S] (u : ι → ι → S → ℂ)
    (hu : ∀ i j, ContinuousOn (u i j) (O i ∩ O j))
    (hc : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k →
      u i j x + u j k x = u i k x) :
    ∃ f : ι → S → ℂ, (∀ i, ContinuousOn (f i) (O i)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → f j x - f i x = u i j x := by
  obtain ⟨ρ,hρ,hs,h1⟩ := partition cov e
  refine ⟨fun i x => ∑ k, ρ k x * u k i x,?_,?_⟩
  · intro i
    apply continuousOn_finsetSum
    intro k _ x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hk : x ∈ O k
    · exact (hρ k).continuousAt.mul ((hu k i).continuousAt
        (((O k).isOpen.inter (O i).isOpen).mem_nhds ⟨hk,hx⟩))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs k x) hk)
      apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [he] with y hy
      simp [hy]
  · intro i j x hi hj
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ k, ρ k x * u i j x := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : x ∈ O k
        · rw [← hc k i j x hk hi hj, mul_add, add_sub_cancel_left]
        · simp [image_eq_zero_of_notMem_tsupport (mt (@hs k x) hk)]
      _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

include cov e in
/-- At degree zero, the character line admits a flat system of topological frames. -/
theorem flat_frames [T2Space S] [CompactSpace S]
    (hz : A.ChernExact) :
    ∃ (b : ι → S → ℂˣ) (a : ι → ι → ℂˣ),
      (∀ i, ContinuousOn (b i) (O i)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j →
        b j x * A.transition i j x = a i j * b i x := by
  obtain ⟨d,hd⟩ := hz
  let u (i j : ι) (x : S) := A.log i j x - d i j * period
  have hu (i j : ι) : ContinuousOn (u i j) (O i ∩ O j) :=
    (A.holomorphic i j).continuousOn.sub continuousOn_const
  have hc (i j k : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) (hk : x ∈ O k) :
      u i j x + u j k x = u i k x := by
    have h := A.period_mul_chernCocycle i j k x hi hj hk
    rw [hd i j k x hi hj hk] at h
    unfold u
    linear_combination -h
  obtain ⟨f,hf,he⟩ := continuous_additive_frames cov e u hu hc
  refine ⟨fun i x => complexExponentialCover (.ofAdd (-f i x)),
    fun i j => complexExponentialCover (.ofAdd (d i j * period)),?_,?_⟩
  · intro i
    exact complexExponentialCover_continuous.comp_continuousOn (hf i).neg
  · intro i j x hi hj
    apply Units.ext
    change Complex.exp (-f j x) * (A.transition i j x : ℂ) =
      Complex.exp (d i j * period) * Complex.exp (-f i x)
    rw [← A.exp_log i j x hi hj, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg Complex.exp
    have h := he i j x hi hj
    unfold u at h
    linear_combination -h

omit [Fintype ι] in
/-- A continuous nowhere-zero section makes the complex Chern cocycle exact. -/
theorem chernExact_of_section
    (doubles : ∀ i j, ((O i : Set S) ∩ O j).Nonempty →
      SimplyConnectedSpace ↥((O i : Set S) ∩ O j))
    (f : ι → S → ℂˣ) (hf : ∀ i, ContinuousOn (f i) (O i))
    (he : ∀ i j x, x ∈ O i → x ∈ O j → f j x = A.transition i j x * f i x) :
    A.ChernExact := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have single (i : ι) : (O i : Set S).Nonempty → SimplyConnectedSpace ↥(O i : Set S) := by
    have h := doubles i i
    rw [inter_self] at h
    exact h
  choose l hl hp using fun i => LiftedTransitions.exists_on_overlap
    complexExponentialCover_covering complexExponentialCover_surjective (O i).isOpen
    (single i) (hf i)
  let b (i j : ι) (x : S) := A.log i j x -
    (Multiplicative.toAdd (l j x) - Multiplicative.toAdd (l i x))
  have fixed (i j : ι) : ∃ z : ℂ, ∀ x, x ∈ O i → x ∈ O j → b i j x = z := by
    let V := (O i : Set S) ∩ O j
    by_cases hn : V.Nonempty
    · have : SimplyConnectedSpace V := doubles i j hn
      have hV : IsPreconnected V := isPreconnected_iff_preconnectedSpace.mpr inferInstance
      have hb : ContinuousOn (fun x => Multiplicative.ofAdd (b i j x)) V :=
        (A.holomorphic i j).continuousOn.sub
          (ContinuousOn.sub ((hl j).mono inter_subset_right) ((hl i).mono inter_subset_left))
      have hz (x : S) (hx : x ∈ V) :
          complexExponentialCover (.ofAdd (b i j x)) = 1 := by
        apply Units.ext
        change Complex.exp (b i j x) = 1
        unfold b
        rw [Complex.exp_sub,Complex.exp_sub,A.exp_log i j x hx.1 hx.2,
          ← complexExponentialCover_val,← complexExponentialCover_val,
          hp j x hx.2,hp i x hx.1,he i j x hx.1 hx.2,Units.val_mul,
          mul_div_cancel_right₀ _ (f i x).ne_zero,div_self (A.transition i j x).ne_zero]
      obtain ⟨x,hx⟩ := hn
      exact ⟨_,fun y hy hy' => congrArg Multiplicative.toAdd
        (complexExponentialCover_covering.constOn_of_comp hV hb
          (fun z hz' w hw => (hz z hz').trans (hz w hw).symm) ⟨hy,hy'⟩ hx)⟩
    · exact ⟨0,fun x hi hj => (hn ⟨x,hi,hj⟩).elim⟩
  choose d hd using fixed
  refine ⟨fun i j => d i j / period,fun i j k x hi hj hk => ?_⟩
  rw [← add_div,← sub_div,eq_div_iff period_ne_zero,A.period_mul_chernCocycle i j k x hi hj hk,
    ← hd i j x hi hj,← hd j k x hj hk,← hd i k x hi hk]
  unfold b
  abel

end Line
end NonlinearHodge.PaperGeometry.Weil.CurveCover
end
