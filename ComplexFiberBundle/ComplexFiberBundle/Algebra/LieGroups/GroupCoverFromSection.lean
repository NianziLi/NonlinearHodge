import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-! # A continuous local section of a group homomorphism -/

noncomputable section

open Set Topology

namespace NonlinearHodge.PaperGeometry.Weil

variable {U G : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (p : U →* G) (hp : Continuous p)

/-- Continuous local sections of a homomorphism trivialize it with
fiber the kernel. The fiber coordinate of `u` is `s(p u)⁻¹ * u`. -/
def groupCoverTrivialization (O : Set G) (hO : IsOpen O) (s : G → U)
    (hs : ContinuousOn s O) (section_id : ∀ x ∈ O, p (s x) = x) :
    Bundle.Trivialization p.ker p := by
  classical
  let fiber (u : U) : p.ker :=
    if h : p u ∈ O then ⟨(s (p u))⁻¹ * u, by
      change p ((s (p u))⁻¹ * u) = 1
      rw [map_mul, map_inv, section_id _ h, inv_mul_cancel]⟩ else 1
  have fiber_eq (u : U) (h : p u ∈ O) : (fiber u).val = (s (p u))⁻¹ * u := by
    simp [fiber,h]
  have contFiber : ContinuousOn fiber (p ⁻¹' O) := by
    have h : IsInducing (Subtype.val : p.ker → U) := ⟨rfl⟩
    apply h.continuousOn_iff.mpr
    exact (((hs.comp hp.continuousOn (fun _ h => h)).inv).mul continuousOn_id).congr
      fun u hu => fiber_eq u hu
  let T : OpenPartialHomeomorph U (G × p.ker) :=
    { toFun := fun u => (p u,fiber u)
      invFun := fun z => s z.1 * z.2.val
      source := p ⁻¹' O
      target := O ×ˢ Set.univ
      map_source' := fun _ h => ⟨h,Set.mem_univ _⟩
      map_target' := by
        intro z hz
        change p (s z.1 * z.2.val) ∈ O
        rw [map_mul, section_id _ hz.1, show p z.2.val = 1 from z.2.property, mul_one]
        exact hz.1
      left_inv' := by
        intro u hu
        change s (p u) * (fiber u).val = u
        rw [fiber_eq u hu, mul_inv_cancel_left]
      right_inv' := by
        intro z hz
        have e : p (s z.1 * z.2.val) = z.1 := by
          rw [map_mul, section_id _ hz.1, show p z.2.val = 1 from z.2.property, mul_one]
        refine Prod.ext e ?_
        apply Subtype.ext
        change (fiber (s z.1 * z.2.val)).val = z.2.val
        rw [fiber_eq _ (e.symm ▸ hz.1), e, inv_mul_cancel_left]
      open_source := hO.preimage hp
      open_target := hO.prod isOpen_univ
      continuousOn_toFun := hp.continuousOn.prodMk contFiber
      continuousOn_invFun := (hs.comp continuous_fst.continuousOn
        (fun (z : G × p.ker) (hz : z ∈ O ×ˢ (Set.univ : Set p.ker)) => hz.1)).mul
        (continuous_subtype_val.comp continuous_snd).continuousOn }
  exact ⟨T,O,hO,rfl,rfl,fun _ _ => rfl⟩

include hp in
/-- A surjective continuous group homomorphism with discrete kernel
and a continuous section near the identity is a covering map. -/
theorem isCoveringMap_of_local_section [DiscreteTopology p.ker] (onto : Function.Surjective p)
    {O : Set G} (hO : IsOpen O) (h1 : (1 : G) ∈ O) (s : G → U)
    (hs : ContinuousOn s O) (section_id : ∀ x ∈ O, p (s x) = x) : IsCoveringMap p := by
  classical
  let O' (x : G) := (fun z => x⁻¹ * z) ⁻¹' O
  let s' (x : G) (z : G) := (onto x).choose * s (x⁻¹ * z)
  have hO' (x : G) : IsOpen (O' x) := hO.preimage (continuous_const.mul continuous_id)
  have hsec (x : G) : ContinuousOn (s' x) (O' x) :=
    continuousOn_const.mul (hs.comp (continuous_const.mul continuous_id).continuousOn (fun _ h => h))
  have hId (x z : G) (h : z ∈ O' x) : p (s' x z) = z := by
    dsimp only [s']
    rw [map_mul, (onto x).choose_spec, section_id _ h, mul_inv_cancel_left]
  apply IsCoveringMap.mk p (fun _ => p.ker)
      (fun x => groupCoverTrivialization p hp (O' x) (hO' x) (s' x) (hsec x) (hId x))
  intro x
  change x⁻¹ * x ∈ O
  rw [inv_mul_cancel]
  exact h1

end NonlinearHodge.PaperGeometry.Weil
