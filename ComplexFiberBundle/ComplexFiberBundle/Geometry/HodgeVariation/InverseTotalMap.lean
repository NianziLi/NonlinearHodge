import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTotalClassMap

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

set_option maxHeartbeats 2400000

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}
  {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]

namespace TotalExtension
variable (H : TotalExtension W V K L o m n f)

/-- Inverse of the original fiber equivalence, transported in its domain. -/
def reverseIso (z : H.E.U) (b : T) (hb : H.E.base z.val = b) :
    Fiber q b ≃ₜ Fiber p z.val := hb ▸ (H.E.iso z).symm

theorem reverse_fiber (z : H.E.U) (b : T) (hb : H.E.base z.val = b) :
    HolomorphicMap (H.reverseIso z b hb) ∧ HolomorphicMap (H.reverseIso z b hb).symm ∧
    (∀ w, H.map (H.reverseIso z b hb w).val = w.val) ∧
    ∀ s, H.reverseIso z b hb (n b s) = m z.val ((H.E.motion z).e.symm s) := by
  subst b
  refine ⟨H.E.inv z,H.E.hol z,?_,?_⟩
  · intro w
    change H.map ((H.E.iso z).symm w).val = w.val
    rw [H.agrees,(H.E.iso z).apply_symm_apply]
  · intro s
    change (H.E.iso z).symm (n _ s) = _
    apply (H.E.iso z).injective
    rw [(H.E.iso z).apply_symm_apply,H.E.change,Equiv.apply_symm_apply]

theorem same_fiber {a b : Y} (h : p a ∈ H.E.U) (e : p a = p b)
    (he : H.map a = H.map b) : a = b := by
  let z : H.E.U := ⟨p a,h⟩
  let u : Fiber p z.val := ⟨a,rfl⟩
  let v : Fiber p z.val := ⟨b,e.symm⟩
  have h' : (H.E.iso z u).val = (H.E.iso z v).val :=
    (H.agrees z u).symm.trans (he.trans (H.agrees z v))
  exact congrArg Subtype.val ((H.E.iso z).injective (Subtype.ext h'))

open Classical in
def inverseMap (g : T → B) (z : Z) : Y :=
  if h : ∃ a, p a = g (q z) ∧ H.map a = z then h.choose
  else (m (g (q z)) ((n (q z)).symm ⟨z,rfl⟩)).val

theorem inverse_spec (g : T → B) (z : Z) (hz : g (q z) ∈ H.E.U)
    (he : H.E.base (g (q z)) = q z) :
    p (H.inverseMap g z) = g (q z) ∧ H.map (H.inverseMap g z) = z := by
  let u : H.E.U := ⟨g (q z),hz⟩
  have hx : ∃ a, p a = g (q z) ∧ H.map a = z :=
    ⟨(H.reverseIso u _ he ⟨z,rfl⟩).val,(H.reverseIso u _ he ⟨z,rfl⟩).property,
      (H.reverse_fiber u _ he).2.2.1 ⟨z,rfl⟩⟩
  rw [inverseMap,dite_eq_left hx]
  exact hx.choose_spec

theorem reverse_center (w : Fiber q y) :
    H.map (f.symm w).val = w.val := by
  rw [H.agrees ⟨x,H.E.mem⟩ (f.symm w),H.E.atCenter,f.apply_symm_apply]

variable (g : T → B)

/-- Local ambient inverses determine the same total map wherever the
base parameter lies in the given branch of the base inverse. -/
theorem inverse_at (hi : HasInverse H)
    (hq : ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 q)
    (gy : g y = x) (ha : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,W) 1 g t)
    (hg : ∀ᶠ t in 𝓝 y, g t ∈ H.E.U ∧ H.E.base (g t) = t) (w : Fiber q y) :
    ∀ᶠ z in 𝓝 w.val, ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,K) 1 (H.inverseMap g) z := by
  obtain ⟨G,hG⟩ := hi _ (f.symm w).property
  rw [H.reverse_center] at hG
  have hq' : Tendsto q (𝓝 w.val) (𝓝 y) := by
    simpa only [w.property] using hq.continuous.tendsto w.val
  have ht := ha.self_of_nhds.continuousAt.tendsto.comp hq'
  rw [gy] at ht
  let F := fun z => (g (q z),z)
  have hf : Tendsto F (𝓝 w.val) (𝓝 (x,w.val)) := ht.prodMk_nhds tendsto_id
  have he : H.inverseMap g =ᶠ[𝓝 w.val] G ∘ F := by
    filter_upwards [hq'.eventually hg,hf.eventually hG] with z hz hz'
    obtain ⟨hp,hm⟩ := H.inverse_spec g z hz.1 hz.2
    exact (hz'.2 _ (Prod.ext hp hm)).symm
  filter_upwards [he.eventuallyEq_nhds,hf.eventually hG,hq'.eventually ha] with z he' h' hg'
  have hd : ContMDiffAt 𝓘(ℂ,L) ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 1 F z :=
    (hg'.comp z (hq z)).prodMk contMDiffAt_id
  exact (h'.1.comp z hd).congr_of_eventuallyEq he'

theorem uniform_inverse [CompactSpace S] (hi : HasInverse H)
    (hq : ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 q)
    (hn : Continuous (fun z : T × S => (n z.1 z.2).val))
    (gy : g y = x) (ha : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,W) 1 g t)
    (hg : ∀ᶠ t in 𝓝 y, g t ∈ H.E.U ∧ H.E.base (g t) = t) :
    ∀ᶠ t in 𝓝 y, ∀ z : Fiber q t, ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,K) 1 (H.inverseMap g) z.val := by
  have hc : ∀ᶠ t in 𝓝 y, ∀ s ∈ (univ : Set S),
      ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,K) 1 (H.inverseMap g) (n t s).val :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      (hn.tendsto (y,s)).eventually (H.inverse_at g hi hq gy ha hg (n y s))
  filter_upwards [hc] with t ht z
  obtain ⟨s,rfl⟩ := (n t).surjective z
  exact ht s (mem_univ _)

end TotalExtension

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
