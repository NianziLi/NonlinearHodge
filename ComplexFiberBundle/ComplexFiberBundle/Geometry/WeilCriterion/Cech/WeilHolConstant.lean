import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilRealPeriods

/-! # Holomorphic scalar functions on a compact connected curve -/

noncomputable section

open Filter TopologicalSpace Topology Set
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.CurveCover

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- A compatible family of holomorphic scalar functions has one common
constant value on the whole cover. -/
theorem hol_constant (F : CurveCover O J) [CompactSpace S] [ConnectedSpace S]
    (f : ι → S → ℂ) (hol : ∀ i, MDifferentiableOn IC IC (f i) (O i))
    (agree : ∀ i j s, s ∈ O i → s ∈ O j → f i s = f j s) :
    ∃ c : ℂ, ∀ i s, s ∈ O i → f i s = c := by
  choose u hu using F.covers
  let g := fun s => f (u s) s
  have eq (i : ι) (s : S) (hs : s ∈ O i) : g s = f i s := agree _ _ s (hu s) hs
  have cont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn := (O (u x)).isOpen.mem_nhds (hu x)
    apply ((hol (u x)).mdifferentiableAt hn).continuousAt.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact eq _ _ hy
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Complex.continuous_im.comp cont).continuousOn
  have top : IsClopen {s | g s = g x} := by
    refine ⟨isClosed_eq cont continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    change g y = g x at hy
    obtain ⟨c,hc⟩ := constant_of_im_max F.frames (F.single (u y)) (hol (u y)) (hu y) (by
      intro z hz
      rw [← eq (u y) z hz, ← eq (u y) y (hu y), hy]
      exact hmax (mem_univ z))
    filter_upwards [(O (u y)).isOpen.mem_nhds (hu y)] with z hz
    rw [← hy, eq (u y) z hz, eq (u y) y (hu y), hc z hz, hc y (hu y)]
  refine ⟨g x, fun i s hs => ?_⟩
  rw [← eq i s hs]
  exact show s ∈ {y | g y = g x} from (top.eq_univ ⟨x,rfl⟩).symm ▸ mem_univ s

end NonlinearHodge.PaperGeometry.Weil.CurveCover
