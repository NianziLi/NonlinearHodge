import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveDiskTrial
import ComplexFiberBundle.Geometry.HodgeVariation.MovingTotal

noncomputable section
open Filter Topology Set TopologicalSpace
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas DiskMotion

set_option maxHeartbeats 2400000

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {σ τ : Type} {C : CurveDisks Y σ} {N : Cover C A τ}

namespace DiskMotion.Cover.Embeddings
variable (E : N.Embeddings) (a : E.base)

def middleOpen (i : τ) : Set (Fiber E.projection a) := {x | x.val.2 ∈ N.U i}

theorem middle_open (i : τ) : IsOpen (E.middleOpen a i) :=
  (E.fiberChart i a).open_source

theorem middle_cover (x : Fiber E.projection a) : ∃ i, x ∈ E.middleOpen a i :=
  N.all x.val.2

def translation : (A × ℂ) ≃ₜ (A × ℂ) :=
  (Homeomorph.subRight a.val).prodCongr (Homeomorph.refl ℂ)

theorem shift (i : τ) (x : Fiber E.projection a) :
    E.translation a (E.totalChart i x.val) = (0,E.fiberChart i a x) := by
  change ((E.chart i (x.val.1.val,x.val.2)).1 - a.val,
    (E.chart i (x.val.1.val,x.val.2)).2) = (0,(E.chart i (a.val,x.val.2)).2)
  rw [show x.val.1 = a from x.property,E.chart_fst,sub_self]

variable [CompleteSpace A]

/-- At any parameter of a moving chart, translate its base coordinate
to zero without changing its actual fiber coordinate. -/
def atParameter : RelativeCover (E.middleOpen a) A (E.base × Y) where
  p := fun y => y.1.val - a.val
  m := Subtype.val
  e i := E.fiberChart i a
  E i := (E.totalChart i).transHomeomorph (E.translation a)
  mem i x hx := E.total_mem i x.val hx
  center i x _ := E.shift a i x
  fst i y _ := congrArg (fun t => t - a.val) (E.total_fst i y)
  hol i j x hi hj := by
    have h := E.total_transition i j x.val (E.total_mem i x.val hi) (E.total_mem j x.val hj)
    have hf : AnalyticAt ℂ (E.translation a).symm (0,E.fiberChart i a x) :=
      (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
    have hg (z : A × ℂ) : AnalyticAt ℂ (E.translation a) z :=
      (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
    have hs : (E.translation a).symm (0,E.fiberChart i a x) = E.totalChart i x.val :=
      (E.translation a).symm_apply_eq.mpr (E.shift a i x).symm
    exact (hg _).comp (h.comp_of_eq hf hs)
  adapted i x hx := E.adapted_fiberChart i a x hx

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {M : Cover D B κ}

/-- The overlap problem at an arbitrary source parameter and a centered
target has a common system of disks with the prescribed middle-fiber map. -/
theorem moving_trial [CompactSpace X] [T2Space X] (T : M.Embeddings)
    (q : X ≃ₜ Fiber E.projection a) (hq : HolomorphicMap q) (hr : HolomorphicMap q.symm) :
    ∃ n, ∃ F : DiskRefinement D M.index M.U (fun i => q ⁻¹' E.middleOpen a i) (Fin n),
      ∃ L : DiskFamily F.disks A (E.base × Y),
        L.p = (fun y => y.1.val - a.val) ∧ L.m = (fun x => (q x).val) ∧
          F.disks.tangentAtlas.Trial L.trans ∧
          F.disks.tangentAtlas.Model (fun i j => (F.targetFamily T).trans j i) := by
  let P := Projective.relabel (E.atParameter a) q hq hr
  obtain ⟨n,F,h₁,h₂⟩ := DiskRefinement.simultaneous T P
    (fun i => (E.middle_open a i).preimage q.continuous) (fun x => E.middle_cover a (q x))
  exact ⟨n,F,F.sourceFamily P,rfl,rfl,h₁,h₂⟩

end DiskMotion.Cover.Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
