import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionSheets
import NonlinearBKNMorphism.Analysis.ChernLu.FiberContraction

/-!
# A suspension with contractible fiber

Contract a single fiber model in each product chart. These contractions
need not commute with the action. The localized deformations give a
homotopy inverse to the projection and identify all continuous sections
up to homotopy.
-/

noncomputable section

open NonlinearHodge.PaperGeometry Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.Schwarz.Suspension

universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    (C : A.Charts B V)

variable [ContractibleSpace Y.carrier]

include C in
private theorem local_collapse (hf : Continuous f) (s : S) :
    ∃ U ∈ 𝓝 s, Nonempty (FiberContraction.LocalCollapse f U) := by
  classical
  obtain ⟨p,rfl⟩ := A.onto s
  obtain ⟨U,hU,ho,d,hd,hr,hp,he⟩ := A.continuous_sheet C hf p
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic Y.carrier
  let T (a : unitInterval × X) := (f a.2,H (a.1,A.read p a.2))
  let G (a : unitInterval × X) := if f a.2 ∈ U then d (T a) else a.2
  refine ⟨U,hU,⟨⟨G,?_,?_,?_,?_⟩⟩⟩
  · intro a ha
    have ht : ContinuousAt T a :=
      (hf.comp continuous_snd).continuousAt.prodMk_nhds
        (H.continuous.continuousAt.comp
          (continuousAt_fst.prodMk_nhds ((hr _ ha).comp continuousAt_snd)))
    apply ((hd (T a) ha).comp ht).congr
    filter_upwards [((hf.comp continuous_snd).continuousAt (x := a)).preimage_mem_nhds
      (ho.mem_nhds ha)] with b hb
    simp [G,show f b.2 ∈ U from hb]
  · intro x
    by_cases hx : f x ∈ U
    · simpa [G,T,hx,H.map_zero_left] using he x hx
    · simp [G,hx]
  · intro a
    by_cases ha : f a.2 ∈ U
    · simp [G,T,ha,hp _ ha]
    · simp [G,ha]
  · intro x x' hx hxx'
    have hx' : f x' ∈ U := hxx' ▸ hx
    simp [G,T,hx',hxx']

include C in
private theorem local_section (s : S) :
    ∃ σ : S → X, ContinuousAt σ s ∧ f ∘ σ =ᶠ[𝓝 s] id := by
  obtain ⟨p,rfl⟩ := A.onto s
  obtain ⟨y,_⟩ := id_nullhomotopic Y.carrier
  refine ⟨fun t => A.display (C.branch p t) y,?_,?_⟩
  · exact C.product.continuous.continuousAt.comp
      ((C.local_inverse p).continuousAt.prodMk_nhds continuousAt_const)
  · filter_upwards [C.right p] with t ht
    exact (A.projects _ _).trans ht

variable [NormedSpace ℝ B] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
    [CompactSpace S] [T2Space S]

include C in
/-- The projection itself gives a homotopy equivalence, with a continuous
section as its inverse. -/
theorem contractible_equivalence (hf : Continuous f) :
    ∃ e : ContinuousMap.HomotopyEquiv X S, e.toFun = ⟨f,hf⟩ ∧
      ∀ s, f (e.invFun s) = s :=
  FiberContraction.equivalence B hf (A.local_collapse C hf) (A.local_section C)

include C in
theorem sections_homotopic (hf : Continuous f) (u v : C(S,X))
    (hu : ∀ s, f (u s) = s) (hv : ∀ s, f (v s) = s) : u.Homotopic v := by
  obtain ⟨e,he,_⟩ := A.contractible_equivalence C hf
  exact FiberContraction.homotopic_right_inverses e u v (by rw [he]; exact hu)
    (by rw [he]; exact hv)

end NonlinearBKNMorphism.Schwarz.Suspension
