import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots

/-!
# Global descent of horizontal closed forms

A small product chart of a submersion supplies a smooth family of local
sections. By Cartan's formula the restrictions of a horizontal closed form
to these sections agree. Connectedness then propagates the equality along
the entire fiber. No global section is chosen.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology

variable {A B C V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M X S : Type*} [TopologicalSpace M] [ChartedSpace C M]
    [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]

/-- A product parametrization near a fiber. The base chart may be any
smooth parametrization j admitting the indicated local inverse k. -/
structure Box (A B V : Type*)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X S : Type*} [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) (s : S) where
  base : Set S
  baseOpen : IsOpen base
  mem : s ∈ base
  O : Set B
  openO : IsOpen O
  k : S → B
  j : B → S
  sectionMap : MapsTo k base O
  sectionSmooth : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k base
  parametrization : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ j O
  right : EqOn (j ∘ k) id base
  Df : Set V
  openDf : IsOpen Df
  connected : IsConnected Df
  p : B × V → X
  smooth : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,A) ∞ p (O ×ˢ Df)
  projection : EqOn (f ∘ p) (j ∘ Prod.fst) (O ×ˢ Df)

namespace Box
variable {f : X → S} {s : S} (c : Box A B V f s)

def lift (z : V) (t : S) : X := c.p (c.k t,z)

theorem smooth_lift (z : V) (hz : z ∈ c.Df) :
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ (c.lift z) c.base :=
  c.smooth.comp (c.sectionSmooth.prodMk_space contMDiffOn_const)
    fun _ ht => ⟨c.sectionMap ht,hz⟩

theorem right_lift (z : V) (hz : z ∈ c.Df) : EqOn (f ∘ c.lift z) id c.base :=
  fun _ ht => (c.projection (show (_, z) ∈ c.O ×ˢ c.Df from ⟨c.sectionMap ht,hz⟩)).trans
    (c.right ht)

theorem lift_derivative (z : V) (hz : z ∈ c.Df) (a : B) :
    D B A (c.lift z) s a =
      D (B × V) A c.p (c.k s,z) (D B B c.k s a, 0) := by
  have hk := c.sectionSmooth.contMDiffAt (c.baseOpen.mem_nhds c.mem)
  have hp := c.smooth.contMDiffAt ((c.openO.prod c.openDf).mem_nhds
      (show (c.k s,z) ∈ c.O ×ˢ c.Df from ⟨c.sectionMap c.mem,hz⟩))
  let i := fun t : B => (t,z)
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (i ∘ c.k) s :=
    hk.prodMk_space (contMDiffAt_const (c := z))
  have hi : HasFDerivAt i (ContinuousLinearMap.inl ℝ B V) (c.k s) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  change D B A (c.p ∘ (i ∘ c.k)) s a = _
  unfold D
  rw [mfderiv_comp s (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_comp s hi.differentiableAt.mdifferentiableAt (hk.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, hi.fderiv]
  rfl

theorem projection_derivative
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (x : B × V) (hx : x ∈ c.O ×ˢ c.Df) (v : B × V) :
    D A B f (c.p x) (D (B × V) A c.p x v) = D B B c.j x.1 v.1 := by
  have hu := (c.openO.prod c.openDf).mem_nhds hx
  have hp := (c.smooth.contMDiffAt hu).mdifferentiableAt (by simp)
  have hj := (c.parametrization.contMDiffAt (c.openO.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) Prod.fst x :=
    (ContinuousLinearMap.fst ℝ B V).differentiableAt.mdifferentiableAt
  have e := (c.projection.eventuallyEq_of_mem hu).mfderiv_eq
    (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp x ((hf _).mdifferentiableAt (by simp)) hp, mfderiv_comp x hj hk,
    mfderiv_eq_fderiv] at e
  have d : D A B f (c.p x) (D (B × V) A c.p x v) = D B B c.j x.1 v.1 := by
    have e' : fderiv ℝ Prod.fst x = ContinuousLinearMap.fst ℝ B V :=
      (ContinuousLinearMap.fst ℝ B V).fderiv
    rw [e'] at e
    exact DFunLike.congr_fun e v
  exact d

theorem vertical {Ω : Subfibrations.TwoForm A X} (hh : Horizontal B f Ω)
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (x : B × V) (hx : x ∈ c.O ×ˢ c.Df) (u v : B × V) (hv : v.1 = 0) :
    plot Ω c.p x ![u,v] = 0 := by
  have d := c.projection_derivative hf x hx v
  rw [hv, map_zero] at d
  have h := hh (c.p x) (D (B × V) A c.p x u) _ d
  exact (val_pull c.p Ω x u v).trans h

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem constant_coefficient {Ω : Subfibrations.TwoForm A X} (hh : Horizontal B f Ω)
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f) (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (a b : B × V) (z w : V) (hz : z ∈ c.Df) (hw : w ∈ c.Df) :
    plot Ω c.p (c.k s,z) ![a,b] = plot Ω c.p (c.k s,w) ![a,b] := by
  have ho := c.openO.prod c.openDf
  obtain ⟨hd,hd'⟩ := smooth_closed_plot hs hc ho c.smooth
  have P : HorizontalPair (ContinuousLinearMap.fst ℝ B V) (plot Ω c.p)
      (fun _ => a) (fun _ => b) (c.O ×ˢ c.Df) :=
    ⟨ho,hd.differentiableOn (by simp),hd',differentiableOn_const _,differentiableOn_const _,
      ⟨a.1,fun _ _ => rfl⟩,⟨b.1,fun _ _ => rfl⟩,fun x hx => c.vertical hh hf x hx a,
      fun x hx => c.vertical hh hf x hx b⟩
  let i := fun t : V => (c.k s,t)
  have hi : DifferentiableOn ℝ i c.Df :=
    ((differentiable_const _).prodMk differentiable_id).differentiableOn
  have ham (x : B × V) (_ : x ∈ c.O ×ˢ c.Df) (v : B × V) (_ : v.1 = 0) :
      fderiv ℝ (fun _ : B × V => (0 : ℝ)) x v =
        - plot Ω c.p x ![VectorField.lieBracket ℝ (fun _ => a) (fun _ => b) x,v] := by
    have zero : VectorField.lieBracket ℝ (fun _ => a) (fun _ => b) x = 0 := by
      rw [VectorField.lieBracket, fderiv_fun_const, fderiv_fun_const]
      exact sub_self _
    rw [zero, (plot Ω c.p x).map_coord_zero (m := ![0,v]) 0 rfl, neg_zero, fderiv_fun_const]
    rfl
  obtain ⟨_,he,_⟩ := P.correction c.openDf c.connected hi (fun _ ht => ⟨c.sectionMap c.mem,ht⟩)
    (s := c.k s) (fun _ _ => rfl) (differentiableOn_const (0 : ℝ)) ham
  exact (he z hz).trans (he w hw).symm

theorem lift_independent {Ω : Subfibrations.TwoForm A X} (hh : Horizontal B f Ω)
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f) (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (z w : V) (hz : z ∈ c.Df) (hw : w ∈ c.Df) :
    val (pullTwo B (c.lift z) Ω) s = val (pullTwo B (c.lift w) Ω) s := by
  apply two_ext
  intro a b
  rw [val_pull, val_pull, c.lift_derivative z hz, c.lift_derivative z hz,
    c.lift_derivative w hw, c.lift_derivative w hw]
  let u := (D B B c.k s a, (0:V))
  let v := (D B B c.k s b, (0:V))
  exact (val_pull c.p Ω (c.k s,z) u v).symm.trans
    ((c.constant_coefficient hh hf hs hc u v z w hz hw).trans (val_pull c.p Ω (c.k s,w) u v))

end Box

end NonlinearBKNMorphism.Coupling.Global

