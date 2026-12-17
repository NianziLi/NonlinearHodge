import ComplexFiberBundle.Geometry.HodgeVariation.RealizedBundleLabels

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E P S G ι κ η M L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S M κ} {H : Charts G L η}

namespace BundleTypes.Rechart

variable {T F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (pr : Principal A D H)

/-- Select a chart over each point of a surjective family of base points.
Its right translates then cover the whole bundle. -/
theorem covering (A : Atlas P E S G ι) (τ : T → S) (hτ : Function.Surjective τ) :
    ∃ a : T → ι, ∀ p : P, ∃ u : T × G, p ∈ (A.c (A.tr (a u.1) u.2)).source := by
  choose σ hσ using fun t => A.sur (τ t)
  choose a ha using fun t => A.cover (σ t)
  refine ⟨a,fun p => ?_⟩
  obtain ⟨t,ht⟩ := hτ (A.π p)
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp ((hσ t).trans ht)
  let x := A.c (a t) (σ t)
  have h : x ∈ (A.c (a t)).target := (A.c (a t)).map_source (ha t)
  have h' : x ∈ (A.c (A.tr (a t) g)).target := (A.tr_target _ _).symm ▸ h
  have he := (A.c (A.tr (a t) g)).map_target h'
  rw [A.tr_inv _ _ _ h,show (A.c (a t)).symm x = σ t from (A.c _).left_inv (ha t),hg] at he
  exact ⟨(t,g),he⟩

variable (e : E ≃L[ℝ] F) (a : T → ι)
    (cover : ∀ p : P, ∃ u : T × G, p ∈ (A.c (A.tr (a u.1) u.2)).source)

/-- Change the chart space by a fixed real linear isomorphism and retain
only the chosen charts and all their translates. -/
def atlas : Atlas P F S G (T × G) where
  c u := (A.c (A.tr (a u.1) u.2)).transHomeomorph e.toHomeomorph
  cover := cover
  change := by
    intro u v x hx hv
    let i := A.tr (a u.1) u.2
    let j := A.tr (a v.1) v.2
    have h := A.change i j (e.symm x) hx hv
    exact e.contDiff.contDiffAt.comp x (h.comp x e.symm.contDiff.contDiffAt)
  π := A.π
  cπ := A.cπ
  oπ := A.oπ
  sur := A.sur
  R := A.R
  cR := A.cR
  fibers := A.fibers
  tr u g := (u.1,u.2*g)
  tr_target := by
    intro u g
    change e.symm ⁻¹' (A.c (A.tr (a u.1) (u.2 * g))).target =
      e.symm ⁻¹' (A.c (A.tr (a u.1) u.2)).target
    rw [A.tr_target,A.tr_target]
  tr_inv := by
    intro u g x hx
    have hh : e.symm x ∈ (A.c (A.tr (a u.1) u.2)).target := hx
    rw [A.tr_target] at hh
    change (A.c (A.tr (a u.1) (u.2 * g))).symm (e.symm x) =
      A.R g ((A.c (A.tr (a u.1) u.2)).symm (e.symm x))
    rw [A.tr_inv _ _ _ hh,A.tr_inv _ _ _ hh,pr.act]

/-- The original local principal trivializations remain smooth in the
reindexed atlas in both directions. -/
theorem principal : Principal (atlas pr e a cover) D H := by
  refine ⟨pr.joint,pr.unit,pr.act,pr.free,?_,?_⟩
  · intro u k x hx hk
    exact (pr.projection (A.tr (a u.1) u.2) k (e.symm x) hx hk).comp x e.symm.contDiff.contDiffAt
  intro s
  obtain ⟨C⟩ := pr.patches s
  refine ⟨⟨C.V,C.op,C.mem,C.σ,C.ρ,C.projects,C.trivial,C.inverse,C.cont,C.contGroup,?_,?_⟩⟩
  · intro k j u y z hy hz hm hu
    exact e.contDiff.contDiffAt.comp (y,z)
      (C.smooth k j (A.tr (a u.1) u.2) y z hy hz hm hu)
  · intro u j x hx hm hj
    exact (C.coSmooth (A.tr (a u.1) u.2) j (e.symm x) hx hm hj).comp x e.symm.contDiff.contDiffAt

/-- Recharting does not change the bundle or the right action. -/
theorem isom : SmoothIsom A (atlas pr e a cover) := by
  refine ⟨Homeomorph.refl P,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro p i u hi hu
    have h := A.change i (A.tr (a u.1) u.2) (A.c i p) ((A.c i).map_source hi)
      (by rw [(A.c i).left_inv hi]; exact hu)
    exact e.contDiff.contDiffAt.comp _ h
  · intro p u i hu hi
    let j := A.tr (a u.1) u.2
    have h : ContDiffAt ℝ ∞ ((A.c i) ∘ (A.c j).symm) (e.symm (e (A.c j p))) := by
      rw [e.symm_apply_apply]
      exact A.change j i (A.c j p) ((A.c j).map_source hu) (by rw [(A.c j).left_inv hu];exact hi)
    exact h.comp (e (A.c j p)) e.symm.contDiff.contDiffAt

end BundleTypes.Rechart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
