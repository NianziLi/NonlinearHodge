import NonlinearBKNMorphism.Analysis.Schwarz.SuspensionSections

/-!
# Continuous coordinates on a sheet of a suspension

The available inverse branches are only specified at their centers.
Near each point in a fixed sheet one can use the branch at that point
instead. Both branches give exactly the same display on the overlap.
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

omit [TopologicalSpace S] [TopologicalSpace X] in
private theorem display_read_of_sheet {p q : P.carrier}
    (hpq : ∀ y, A.read p (A.display q y) = y) (x : X) (hx : f x = A.π q) :
    A.display q (A.read p x) = x := by
  rw [← A.display_read q x hx,hpq]

private theorem branch_tends (p : P.carrier) :
    Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
  simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto

include C in
/-- Above a neighborhood of the chosen point, the sheet gives a genuine
continuous product presentation of the fibers. -/
theorem continuous_sheet (hf : Continuous f) (p : P.carrier) :
    ∃ U ∈ 𝓝 (A.π p), IsOpen U ∧
      ∃ d : S × Y.carrier → X, (∀ a, a.1 ∈ U → ContinuousAt d a) ∧
        (∀ x, f x ∈ U → ContinuousAt (A.read p) x) ∧
        (∀ s ∈ U, ∀ y, f (d (s,y)) = s) ∧ (∀ x, f x ∈ U → d (f x,A.read p x) = x) := by
  let U := interior {s : S | A.π (C.branch p s) = s ∧
    ∀ᶠ r in 𝓝 (C.branch p s), ∀ y, A.read p (A.display r y) = y}
  have hU : U ∈ 𝓝 (A.π p) :=
    interior_mem_nhds.mpr ((C.right p).and
      ((A.branch_tends C p).eventually (A.inverse p).eventually_nhds))
  let d (a : S × Y.carrier) := A.display (C.branch p a.1) a.2
  have hh (s : S) (hs : s ∈ U) :
      A.π (C.branch p s) = s ∧ ∀ᶠ r in 𝓝 (C.branch p s), ∀ y, A.read p (A.display r y) = y :=
    interior_subset hs
  have hc (s : S) (hs : s ∈ U) :
      ContinuousAt (C.branch (C.branch p s)) s ∧
      ∀ᶠ t in 𝓝 s, A.π (C.branch (C.branch p s) t) = t ∧
        (∀ y, A.read p (A.display (C.branch (C.branch p s) t) y) = y) ∧
        (∀ y, A.read (C.branch p s) (A.display (C.branch (C.branch p s) t) y) = y) := by
    let q := C.branch p s
    have hq : A.π q = s := (hh s hs).1
    have ht : Tendsto (C.branch q) (𝓝 s) (𝓝 q) := hq ▸ A.branch_tends C q
    refine ⟨?_,?_⟩
    · have hb := (C.local_inverse q).continuousAt
      rw [hq] at hb
      exact hb
    · have hr : A.π ∘ C.branch q =ᶠ[𝓝 s] id := hq ▸ C.right q
      exact hr.and ((ht.eventually (hh s hs).2).and (ht.eventually (A.inverse q)))
  refine ⟨U,hU,isOpen_interior,d,?_,?_,?_,?_⟩
  · rintro ⟨s,y⟩ hs
    let q := C.branch p s
    have hb : ContinuousAt (fun a : S × Y.carrier => C.branch q a.1) (s,y) :=
      (hc s hs).1.comp_of_eq continuousAt_fst rfl
    have hd := C.product.continuous.continuousAt.comp (hb.prodMk_nhds continuousAt_snd)
    apply hd.congr
    filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (s,y))
      (isOpen_interior.mem_nhds hs), continuousAt_fst.eventually (hc s hs).2] with a ha hb'
    let r := C.branch q a.1
    change A.display r a.2 = A.display (C.branch p a.1) a.2
    have he : f (A.display r a.2) = A.π (C.branch p a.1) :=
      (A.projects _ _).trans (hb'.1.trans (hh a.1 ha).1.symm)
    exact ((A.display_read_of_sheet (hh a.1 ha).2.self_of_nhds _ he).symm.trans
      (congrArg (A.display (C.branch p a.1)) (hb'.2.1 a.2)))
  · intro x hx
    let q := C.branch p (f x)
    have hq : f x = A.π q := (hh _ hx).1.symm
    have hread : ContinuousAt (A.read q) x := by
      rw [← A.display_read q x hq]
      exact (C.coordinate q _).continuousAt
    apply hread.congr
    filter_upwards [hf.continuousAt.eventually (hc _ hx).2] with z hz
    have he := A.display_read (C.branch q (f z)) z hz.1.symm
    exact (congrArg (A.read q) he.symm).trans ((hz.2.2 _).trans
      ((hz.2.1 _).symm.trans (congrArg (A.read p) he)))
  · exact fun s hs y => (A.projects _ _).trans (hh s hs).1
  · exact fun x hx => A.display_read_of_sheet (hh _ hx).2.self_of_nhds _ (hh _ hx).1.symm

end NonlinearBKNMorphism.Schwarz.Suspension
