import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Homotopy.Contractible

/-!
# Local contractions of the fibers over a compact manifold

Multiply the time variable in a local contraction by a bump pulled
back from the base. Its endpoint collapses every fiber above the
plateau. Composing such maps preserves every earlier collapse, without
requiring any compatibility of the chosen centers of contraction.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.FiberContraction

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}

/-- A fiberwise deformation which contracts the fibers over a set.
Only the restriction over that set needs to be continuous. -/
structure LocalCollapse (f : X → S) (U : Set S) where
  H : unitInterval × X → X
  continuous : ∀ a, f a.2 ∈ U → ContinuousAt H a
  start : ∀ x, H (0,x) = x
  projects : ∀ a, f (H a) = f a.2
  collapse : ∀ x y, f x ∈ U → f x = f y → H (1,x) = H (1,y)

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]

include B in
private theorem patch (hf : Continuous f) (s : S) {U : Set S} (hu : U ∈ 𝓝 s)
    (P : LocalCollapse f U) :
    ∃ W : Set S, s ∈ W ∧ IsOpen W ∧ ∃ d : C(X,X),
      (ContinuousMap.id X).Homotopic d ∧ (∀ x, f (d x) = f x) ∧
      ∀ x y, f x ∈ W → f x = f y → d x = d y := by
  obtain ⟨χ,_,hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,B)) s).mem_iff.mp hu
  let W := interior {z : S | χ z = 1}
  let b (x : X) : unitInterval := ⟨χ (f x),χ.mem_Icc⟩
  have hb : Continuous b := (χ.continuous.comp hf).subtype_mk _
  let t (a : unitInterval × X) := (a.1 * b a.2,a.2)
  have ht : Continuous t := (continuous_fst.mul (hb.comp continuous_snd)).prodMk continuous_snd
  let H := P.H ∘ t
  have hc : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro a
    by_cases h : f a.2 ∈ tsupport χ
    · exact (P.continuous (t a) (hχ h)).comp ht.continuousAt
    · apply continuousAt_snd.congr
      filter_upwards [((hf.comp continuous_snd).continuousAt (x := a)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with z hz
      have he : b z.2 = 0 := Subtype.ext (Function.notMem_support.mp
        (fun h' => hz (subset_tsupport χ h')))
      change z.2 = P.H (z.1 * b z.2,z.2)
      rw [he,mul_zero,P.start]
  let d : C(X,X) := ⟨fun x => H (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨W,mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one,isOpen_interior,d,?_,
    fun x => P.projects (t (1,x)),?_⟩
  · refine ⟨⟨⟨H,hc⟩,?_,fun _ => rfl⟩⟩
    intro x
    change P.H (0 * b x,x) = x
    rw [zero_mul,P.start]
  · intro x y hx hxy
    have hx' : χ (f x) = 1 := interior_subset hx
    have hu' : f x ∈ U := hχ (subset_tsupport _ (show χ (f x) ≠ 0 by rw [hx']; exact one_ne_zero))
    have hb₁ : b x = 1 := Subtype.ext hx'
    have hb₂ : b y = 1 := Subtype.ext (show χ (f y) = 1 by rwa [← hxy])
    change P.H (1 * b x,x) = P.H (1 * b y,y)
    rw [hb₁,hb₂,one_mul]
    exact P.collapse x y hu' hxy

include B in
/-- A fiber-preserving map homotopic to the identity and constant on
each fiber. No pre-existing global section is required. -/
theorem collapse [CompactSpace S] (hf : Continuous f)
    (localData : ∀ s, ∃ U ∈ 𝓝 s, Nonempty (LocalCollapse f U)) :
    ∃ d : C(X,X), (ContinuousMap.id X).Homotopic d ∧ (∀ x, f (d x) = f x) ∧
      ∀ x y, f x = f y → d x = d y := by
  classical
  have hex (s : S) : ∃ W : Set S, s ∈ W ∧ IsOpen W ∧ ∃ d : C(X,X),
      (ContinuousMap.id X).Homotopic d ∧ (∀ x, f (d x) = f x) ∧
      ∀ x y, f x ∈ W → f x = f y → d x = d y := by
    obtain ⟨_,hu,⟨P⟩⟩ := localData s
    exact patch B hf s hu P
  choose W hW ho D hd hp he using hex
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x,hW x⟩)
  have aux (t : Finset S) : ∃ d : C(X,X), (ContinuousMap.id X).Homotopic d ∧
      (∀ x, f (d x) = f x) ∧ ∀ x y, f x ∈ (⋃ i ∈ t, W i) → f x = f y → d x = d y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨ContinuousMap.id X,.refl _,fun _ => rfl,fun _ _ h => by simp at h⟩
    | @insert i t _ ih =>
      obtain ⟨d,hd',hp',he'⟩ := ih
      refine ⟨(D i).comp d,(hd i).comp hd',fun x => (hp i _).trans (hp' x),?_⟩
      intro x y hx hxy
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he _ _ _ (by rwa [hp']) (by rw [hp',hp',hxy])
      · exact congrArg (D i) (he' x y (mem_iUnion₂.mpr ⟨j,hj,hxj⟩) hxy)
  obtain ⟨d,h₁,h₂,h₃⟩ := aux s
  exact ⟨d,h₁,h₂,fun x y => h₃ x y (hs (mem_univ _))⟩

include B in
/-- Local sections allow the collapsed map to descend to the base.
The resulting homotopy inverse is a genuine continuous section. -/
theorem equivalence [CompactSpace S] (hf : Continuous f)
    (localData : ∀ s, ∃ U ∈ 𝓝 s, Nonempty (LocalCollapse f U))
    (localSection : ∀ s, ∃ σ : S → X, ContinuousAt σ s ∧ f ∘ σ =ᶠ[𝓝 s] id) :
    ∃ e : ContinuousMap.HomotopyEquiv X S, e.toFun = ⟨f,hf⟩ ∧
      ∀ s, f (e.invFun s) = s := by
  obtain ⟨d,hd,hp,he⟩ := collapse B hf localData
  choose σ hc hs using localSection
  have h (s : S) : f (σ s s) = s := (hs s).eq_of_nhds
  let q (s : S) := d (σ s s)
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply (d.continuous.continuousAt.comp (hc s)).congr
    filter_upwards [hs s] with t ht
    exact he _ _ (ht.trans (h t).symm)
  let Q : C(S,X) := ⟨q,hq⟩
  let F : C(X,S) := ⟨f,hf⟩
  have hright (s : S) : f (Q s) = s := (hp _).trans (h s)
  have hleft : Q.comp F = d := by
    ext x
    exact he _ _ (h (f x))
  refine ⟨⟨F,Q,?_,?_⟩,rfl,hright⟩
  · rw [hleft]
    exact hd.symm
  · rw [show F.comp Q = ContinuousMap.id S from ContinuousMap.ext hright]

omit [T2Space S] in
/-- Two right inverses of a homotopy equivalence are homotopic. -/
theorem homotopic_right_inverses (e : ContinuousMap.HomotopyEquiv X S)
    (u v : C(S,X)) (hu : ∀ s, e.toFun (u s) = s) (hv : ∀ s, e.toFun (v s) = s) :
    u.Homotopic v := by
  have h (a : C(S,X)) (ha : ∀ s, e.toFun (a s) = s) : e.invFun.Homotopic a := by
    have ha' := e.left_inv.comp (ContinuousMap.Homotopic.refl a)
    have he : (e.invFun.comp e.toFun).comp a = e.invFun :=
      ContinuousMap.ext fun s => congrArg e.invFun (ha s)
    rw [he] at ha'
    exact ha'
  exact (h u hu).symm.trans (h v hv)

end NonlinearBKNMorphism.FiberContraction
