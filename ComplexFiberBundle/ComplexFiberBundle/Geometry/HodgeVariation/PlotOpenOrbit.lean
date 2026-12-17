import ComplexFiberBundle.Geometry.HodgeVariation.PlotDiscriminant
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {n : ℕ} {V : Set (Coord n)} {f : Coord n → Coord n}
    {F : Coord n → ℂ} {x : Coord n} {Γ : Type} [Group Γ] [Finite Γ]

/-- An open holomorphic map with fibers the orbits of a finite action.
The action equations are only required on the open source. -/
structure OpenOrbit (V : Set (Coord n)) (f : Coord n → Coord n)
    (a : Γ → Coord n → Coord n) : Prop where
  op : IsOpen V
  open_map : ∀ W ⊆ V, IsOpen W → IsOpen (f '' W)
  hol : ∀ z ∈ V, DifferentiableAt ℂ f z
  mem : ∀ g z, z ∈ V → a g z ∈ V
  act : ∀ g z, z ∈ V → DifferentiableAt ℂ (a g) z
  identity : ∀ z ∈ V, a 1 z = z
  composition : ∀ g h z, z ∈ V → a (g * h) z = a g (a h z)
  orbits : ∀ z ∈ V, ∀ y ∈ V, f z = f y ↔ ∃ g, a g z = y

namespace OpenOrbit

variable {a : Γ → Coord n → Coord n} (C : OpenOrbit V f a)

include C
omit [Finite Γ] in
theorem invariant (g : Γ) (hx : x ∈ V) : f (a g x) = f x :=
  ((C.orbits x hx _ (C.mem g x hx)).mpr ⟨g,rfl⟩).symm

omit [Finite Γ] in
theorem translate (g : Γ) (hx : x ∈ V)
    (hs : Function.Surjective (fderiv ℂ f x)) : Jac f (a g x) ≠ 0 := by
  have he : f ∘ a g =ᶠ[𝓝 x] f :=
    (C.op.eventually_mem hx).mono fun _ hz => C.invariant g hz
  have hr := (((C.hol _ (C.mem g _ hx)).hasFDerivAt.comp x
    (C.act g _ hx).hasFDerivAt).congr_of_eventuallyEq he.symm).fderiv
  rw [hr] at hs
  apply jac_regular
  intro v
  obtain ⟨z,hz⟩ := hs v
  exact ⟨fderiv ℂ (a g) x z,hz⟩

theorem discriminant :
    ∃ h : Coord n → ℂ, ∀ z ∈ V,
      DifferentiableAt ℂ h (f z) ∧ (h (f z) ≠ 0 ↔ Function.Surjective (fderiv ℂ f z)) := by
  let _ := Fintype.ofFinite Γ
  let P := fun (s : Finset Γ) (z : Coord n) => ∏ g ∈ s, Jac f (a g z)
  let A := P Finset.univ
  let B := P (Finset.univ.erase 1)
  have hP (s : Finset Γ) (z : Coord n) (hz : z ∈ V) : DifferentiableAt ℂ (P s) z := by
    unfold P
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
    | insert g s hg ih =>
      simp only [Finset.prod_insert hg]
      exact ((jac_hol ((C.op.eventually_mem (C.mem g _ hz)).mono C.hol)).comp z
        (C.act g _ hz)).mul ih
  have hA (z : Coord n) (hz : z ∈ V) : Jac f z * B z = A z := by
    have h := Finset.mul_prod_erase Finset.univ (fun g => Jac f (a g z))
      (Finset.mem_univ (1 : Γ))
    rw [C.identity z hz] at h
    exact h
  have hfix (y z : Coord n) (hy : y ∈ V) (hz : z ∈ V) (he : f y = f z) :
      A y = A z := by
    obtain ⟨g,rfl⟩ := (C.orbits y hy z hz).mp he
    unfold A P
    simp_rw [← C.composition _ _ y hy]
    exact (Equiv.prod_comp (Equiv.mulRight g) (fun i => Jac f (a i y))).symm
  let h := fun t => if ht : ∃ z ∈ V, f z = t then A ht.choose ^ 3 else 0
  have he (z : Coord n) (hz : z ∈ V) : h (f z) = A z ^ 3 := by
    have ht : ∃ y ∈ V, f y = f z := ⟨z,hz,rfl⟩
    unfold h
    rw [dite_eq_left ht, hfix ht.choose z ht.choose_spec.1 hz ht.choose_spec.2]
  refine ⟨h,fun z hz => ⟨cube_descends C.op hz C.open_map C.hol (hP _)
    (fun y hy => (hP _ y hy).continuousAt) hA he,?_⟩⟩
  rw [he z hz]
  constructor
  · intro hn
    have hJ : Jac f z ≠ 0 := by
      intro hc
      rw [← hA z hz,hc,zero_mul] at hn
      exact hn (by norm_num)
    exact ((fderiv ℂ f z).toLinearMap.equivOfDetNeZero hJ).surjective
  · intro hs
    exact pow_ne_zero 3 (Finset.prod_ne_zero_iff.mpr (fun g _ => C.translate g hz hs))

/-- Holomorphicity descends through finite orbit maps, without a choice
of local holomorphic lifts, including at branch values. -/
theorem descent (hx : x ∈ V) (hF : ∀ z ∈ V, DifferentiableAt ℂ (F ∘ f) z) :
    DifferentiableAt ℂ F (f x) := by
  obtain ⟨h,hh⟩ := C.discriminant
  refine zero_set_extension (h := h)
    (open_transfer C.op hx C.open_map ((C.op.eventually_mem hx).mono
      fun z hz => transfer_cont C.op hz C.open_map (hF z hz).continuousAt))
    (open_transfer C.op hx C.open_map ((C.op.eventually_mem hx).mono fun z hz => (hh z hz).1))
    ?_ (open_transfer C.op hx C.open_map ((C.op.eventually_mem hx).mono
      fun z hz hn => regular_descent ((C.op.eventually_mem hz).mono C.hol)
        (jac_regular ((hh z hz).2.mp hn)) (hF z hz)))
  intro hn
  obtain ⟨W,hw,oW,hxW⟩ := _root_.mem_nhds_iff.mp
    (hn.and ((C.open_map V (Subset.refl _) C.op).eventually_mem ⟨x,hx,rfl⟩))
  obtain ⟨z,hz,hzW,hs⟩ := regular_preimage C.hol oW ⟨f x,hxW⟩
    (fun _ hy => (hw hy).2)
  exact (hw hzW).1 ((hh z hz).2.mpr hs)

end OpenOrbit

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
