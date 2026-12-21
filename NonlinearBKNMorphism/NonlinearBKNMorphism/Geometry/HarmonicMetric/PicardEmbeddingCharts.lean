import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardEmbedding
import Mathlib.Geometry.Manifold.Immersion

/-!
# Normal form of the elliptic fibre inclusions

On a chart centred in the base direction the fibre is obtained by setting
the first coordinate to zero. The other two coordinates are holomorphic
coordinates on the unitary ruling, with inverse given by gauge recovery.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Complex Set Filter Topology Manifold
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "K" => 𝓘(ℂ,M)

namespace Slice

/-- Reorder the model coordinates, putting the normal coordinate first. -/
def reorder : (Coord 2 × ℂ) ≃L[ℂ] M :=
  (show (Coord 2 × ℂ) ≃ₗ[ℂ] M from {
    toFun := fun p => ((p.2,p.1 0),p.1 1)
    invFun := fun x => (![x.1.2,x.2],x.1.1)
    left_inv := by
      intro p
      refine Prod.ext ?_ rfl
      funext k
      fin_cases k <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

def drop (x : M) : Coord 2 := ![x.1.2,x.2]

def put (c : ℂ) (v : Coord 2) : M := ((c,v 0),v 1)

theorem drop_hol : ContDiff ℂ ∞ drop := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact contDiff_fst.snd
  · exact contDiff_snd

theorem put_hol (c : ℂ) : ContDiff ℂ ∞ (put c) := by
  have hf : ∀ i : Fin 2, ContDiff ℂ ∞ (fun y : Coord 2 => y i) := contDiff_pi.mp contDiff_id
  exact (contDiff_const.prodMk (hf 0)).prodMk (hf 1)

theorem put_drop {c : ℂ} {x : M} (h : x.1.1 = c) : put c (drop x) = x := by
  rw [← h]
  rfl

theorem drop_put (c : ℂ) (v : Coord 2) : drop (put c v) = v := by
  funext k
  fin_cases k <;> rfl

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (Coord 2) X]
  [TopologicalSpace Y] [ChartedSpace M Y] [IsManifold J₂ ∞ X] [IsManifold K ∞ Y]

/-- A chart on which the image is a whole slice, together with the
holomorphic recovery from that slice, gives an immersion chart. -/
theorem immersion {f : X → Y} (hf : ContMDiff J₂ K ∞ f) (hinj : Function.Injective f)
    (e : OpenPartialHomeomorph Y M) (he : e ∈ IsManifold.maximalAtlas K ∞ Y)
    (g : Y → X) (hg : ∀ y ∈ e.source, ContMDiffAt K J₂ ∞ g y)
    (c : ℂ) (h₁ : ∀ t, f t ∈ e.source → (e (f t)).1.1 = c)
    (h₂ : ∀ y ∈ e.source, (e y).1.1 = c → f (g y) = y)
    {x : X} (hx : f x ∈ e.source) :
    IsImmersionAtOfComplement ℂ J₂ K ∞ f x := by
  let a := fun t => drop (e (f t))
  let b := fun v => g (e.symm (put c v))
  have ha (t) (ht : f t ∈ e.source) : ContMDiffAt J₂ J₂ ∞ a t :=
    drop_hol.contDiffAt.comp_contMDiffAt ((contMDiffAt_of_mem_maximalAtlas he ht).comp t (hf t))
  have hb (v) (hv : put c v ∈ e.target) : ContMDiffAt J₂ J₂ ∞ b v :=
    (hg _ (e.map_target hv)).comp v
      ((contMDiffAt_symm_of_mem_maximalAtlas he hv).comp v (put_hol c).contDiffAt.contMDiffAt)
  have heq (v) (hv : put c v ∈ e.target) : f (b v) = e.symm (put c v) := by
    apply h₂ _ (e.map_target hv)
    rw [e.right_inv hv]
    rfl
  let d : OpenPartialHomeomorph X (Coord 2) := {
    source := f ⁻¹' e.source
    target := put c ⁻¹' e.target
    toFun := a
    invFun := b
    open_source := e.open_source.preimage hf.continuous
    open_target := e.open_target.preimage (put_hol c).continuous
    map_source' := by
      intro t ht
      change put c (drop (e (f t))) ∈ e.target
      rw [put_drop (h₁ t ht)]
      exact e.map_source ht
    map_target' := by
      intro v hv
      change f (b v) ∈ e.source
      rw [heq v hv]
      exact e.map_target hv
    left_inv' := by
      intro t ht
      apply hinj
      change f (g (e.symm (put c (drop (e (f t)))))) = f t
      rw [put_drop (h₁ t ht),e.left_inv ht]
      exact h₂ _ ht (h₁ t ht)
    right_inv' := by
      intro v hv
      change drop (e (f (b v))) = v
      rw [heq v hv,e.right_inv hv,drop_put]
    continuousOn_toFun := fun t ht => (ha t ht).continuousAt.continuousWithinAt
    continuousOn_invFun := fun v hv => (hb v hv).continuousAt.continuousWithinAt }
  have hd : d ∈ IsManifold.maximalAtlas J₂ ∞ X :=
    d.mem_maximalAtlas_of_contMDiffOn (fun t ht => (ha t ht).contMDiffWithinAt)
      (fun v hv => (hb v hv).contMDiffWithinAt)
  let z : M := ((c,0),0)
  let q := e.transHomeomorph (Homeomorph.subRight z)
  have hq : q ∈ IsManifold.maximalAtlas K ∞ Y := by
    apply q.mem_maximalAtlas_of_contMDiffOn
    · intro y hy
      have h : ContDiff ℂ ∞ (fun m : M => m - z) := contDiff_id.sub contDiff_const
      exact (h.contDiffAt.comp_contMDiffAt
        (contMDiffAt_of_mem_maximalAtlas he hy)).contMDiffWithinAt
    · intro y hy
      have hy' : y + z ∈ e.target := hy
      have h : ContDiff ℂ ∞ (fun m : M => m + z) := contDiff_id.add contDiff_const
      exact ((contMDiffAt_symm_of_mem_maximalAtlas he hy').comp y
        h.contDiffAt.contMDiffAt).contMDiffWithinAt
  refine IsImmersionAtOfComplement.mk_of_charts reorder d q hx hx hd hq
    (fun _ h => h) ?_
  intro v hv
  rw [OpenPartialHomeomorph.extend_target] at hv
  have ht : put c v ∈ e.target := hv.1
  change e (f (b v)) - z = ((0,v 0),v 1)
  rw [heq v ht,e.right_inv ht]
  simp [put,z,Prod.mk_sub_mk]

end Slice

namespace Branch

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  [IsManifold J ∞ S] (B : Branch S) (i s : S) (hi : s ∈ B.U i) (u : ℂ)

/-- The inclusion is a complex immersion with a one-dimensional complement. -/
theorem fiber_isImmersion (hu : u = B.multiplier i s) :
    IsImmersion J₂ K ∞ (B.fiber i s hi u) := by
  refine ⟨ℂ,inferInstance,inferInstance,?_⟩
  intro y
  obtain ⟨a,b,hp⟩ := B.fiber_chart_cover i s hi u y
  refine Slice.immersion (B.fiber_hol i s hi u hu) (B.fiber_bijective i s hi u hu).1
    (B.atlas.localChart i s a b)
    (IsManifold.subset_maximalAtlas (B.atlas.chart_mem i s a b))
    (B.recover i s hi u a b) (fun _ h => B.recover_hol i s hi u a b h)
    (chartAt ℂ s s) ?_ ?_ hp
  · intro t _
    exact congrArg (fun x => chartAt ℂ s x.1) (B.proj_fiber i s hi u t)
  · intro p h he
    apply B.fiber_recover i s hi u hu a b h
    exact (chartAt ℂ s).injOn ((B.atlas.chart_source _ _ _ _ _).mp h).2.1.1
      (mem_chart_source _ _) he

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
