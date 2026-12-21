import NonlinearBKNMorphism.Analysis.Bochner.SymplecticLift
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianStability

/-!
# Vertical Hamiltonian duality

Invert the negative contraction by the relative Kähler form. In an adapted
chart this is the smooth inverse of the vertical block of the two-form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Filter Set Graphs Graphs.Hamiltonian Coupling Coupling.Global Sections Bochner
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z a

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "K" => ContMDiffMap 𝓘(ℝ,V) 𝓘(ℝ,ℝ) Y ℝ ∞

set_option maxHeartbeats 1000000

open NonlinearHodge.PaperGeometry.RelativeSymplectic
open private contract from NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric

/-- Negative contraction identifies each vertical tangent with its dual. -/
def negativeDual (x : X) :
    verticalSpace B V P.f x ≃ₗ[ℝ] Module.Dual ℝ (verticalSpace B V P.f x) := by
  let A := verticalSpace B V P.f x
  let L : A →ₗ[ℝ] Module.Dual ℝ A :=
    -((bilinear (val (connectionTwo g H) x)).compl₁₂ A.subtype A.subtype)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hn
    have he : -val (connectionTwo g H) x ![u.val,(P.J x u).val] = 0 :=
      LinearMap.congr_fun hu (P.J x u)
    exact ((g.kahler (P.f x) ⟨x,rfl⟩).1 u hn).ne'
      (((connectionTwo_induces g H).restricts x u (P.J x u)).symm.trans (neg_eq_zero.mp he))
  exact LinearEquiv.ofBijective L ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ A = Module.finrank ℝ (Module.Dual ℝ A) by simp)).mp hi⟩

theorem negativeDual_apply (x : X) (u v : verticalSpace B V P.f x) :
    negativeDual P g H x u v = -val (connectionTwo g H) x ![u.val,v.val] := rfl

/-- Smooth coefficient of the negative inverse in a bundle chart. -/
theorem dual_block (q : RelativeChart P) {x : X} (hx : x ∈ q.c.source) :
    ∃ L : E → (V →L[ℝ] ℝ) →L[ℝ] V, ContDiffAt ℝ ∞ L (q.c x) ∧
      ∀ y ∈ q.c.target, ∀ u : verticalSpace B V P.f (q.c.symm y), ∀ l : V →L[ℝ] ℝ,
        (∀ v : V, l v =
          -val (connectionTwo g H) (q.c.symm y) ![u.val,D E E q.c.symm y (0,v)]) →
        u.val = D E E q.c.symm y (0,L y l) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let Ω := connectionTwo g H
  have pos : SymplecticLift.Positive P Ω := by
    intro t u hu
    exact lt_of_lt_of_eq ((g.kahler (P.f t) ⟨t,rfl⟩).1 u hu)
      ((connectionTwo_induces g H).restricts t u (P.J t u)).symm
  let C : Coupling.TwoForm E →L[ℝ] Form E := contract
  let η (y : E) := C (plot Ω q.c.symm y)
  let A (y : E) := fiberBlock (η y)
  have hη : ContDiffAt ℝ ∞ η (q.c x) := by
    have h := (regularity_plot (connectionTwo_smooth g H) q.c.open_target q.inverse).1.contDiffAt
      (q.c.open_target.mem_nhds (q.c.map_source hx))
    exact (show ContDiff ℝ ∞ C from ContinuousLinearMap.contDiff _).contDiffAt.comp _ h
  have ha : ContDiffAt ℝ ∞ A (q.c x) :=
    (show ContDiff ℝ ∞ (fiberBlock (B := B) (V := V) : Form E → Form V) from
      ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := Form E) (F := Form V) _).contDiffAt.comp _ hη
  have hn (y : E) (hy : y ∈ q.c.target) : FiberNondegenerate (η y) :=
    SymplecticLift.nondegenerate pos q y hy
  have hi : ContDiffAt ℝ ∞ (fun y => (A y).inverse) (q.c x) :=
    (contDiffAt_map_inverse (n := ∞) (fiberEquiv (η _) (hn _ (q.c.map_source hx)))).comp (f := A) (q.c x) ha
  refine ⟨fun y => -(A y).inverse,hi.neg,?_⟩
  intro y hy u l hl
  obtain ⟨w,hw⟩ := SymplecticLift.vertical_repr q y hy u
  let e := fiberEquiv (η y) (hn y hy)
  have he : l = -(e w) := by
    ext v
    rw [hl,← hw]
    change _ = -plot Ω q.c.symm y ![(0,w),(0,v)]
    rw [plot_eval]
  rw [← hw,he]
  change _ = D E E q.c.symm y (0,(-e.toContinuousLinearMap.inverse) (-(e w)))
  rw [ContinuousLinearMap.inverse_equiv]
  simp

private theorem partial_smooth {N T R : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {G : N × T → ℝ} {p : N × T} (h : ContDiffAt ℝ ∞ G p) (i : R →L[ℝ] T) :
    ContDiffAt ℝ ∞ (fun q : N × T => (fderiv ℝ (fun w => G (q.1,w)) q.2).comp i) p := by
  have hh := (h.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ N T))
  apply (hh.clm_comp (contDiffAt_const (c := i))).congr_of_eventuallyEq
  have h' : ContDiffAt ℝ 1 G p := h.of_le (by simp)
  filter_upwards [h'.eventually (by simp)] with q hq
  have d : HasFDerivAt (fun w : T => (q.1,w)) (ContinuousLinearMap.inr ℝ N T) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact congrArg (fun L : T →L[ℝ] ℝ => L.comp i)
    ((hq.differentiableAt_one.hasFDerivAt.comp q.2 d).fderiv)

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]

local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance : IsManifold 𝓘(ℝ,D) ∞ M := realBaseSmooth D M
local notation "IM" => 𝓘(ℝ,D)

/-- Smoothness of the derivative in the vertical coordinate, including the
external parameters. Only the germ of the joint function at the point enters. -/
theorem vertical_derivative_smooth (q : RelativeChart P) {x : X}
    (hx : x ∈ q.c.source) {y : M} {f : M × X → ℝ}
    (hf : ContMDiffAt ((IM).prod IX) IR ∞ f (y,x)) :
    ContMDiffAt ((IM).prod IX) 𝓘(ℝ,V →L[ℝ] ℝ) ∞
      (fun p : M × X => (fderiv ℝ (fun v => f (p.1,q.c.symm v)) (q.c p.2)).comp
        (ContinuousLinearMap.inr ℝ B V)) (y,x) := by
  let d := chartAt D y
  have hy : y ∈ d.source := mem_chart_source _ _
  have h₁ : ContMDiffAt IM IM ∞ d.symm (d y) :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hy))
  have h₂ := q.inverse.contMDiffAt (q.c.open_target.mem_nhds (q.c.map_source hx))
  have d₁ : ContMDiffAt 𝓘(ℝ,D × E) IM ∞ Prod.fst (d y,q.c x) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have d₂ : ContMDiffAt 𝓘(ℝ,D × E) IX ∞ Prod.snd (d y,q.c x) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  let G (t : D × E) := f (d.symm t.1,q.c.symm t.2)
  have hG : ContDiffAt ℝ ∞ G (d y,q.c x) := by
    have hf' : ContMDiffAt ((IM).prod IX) IR ∞ f (d.symm (d y),q.c.symm (q.c x)) := by
      rwa [d.left_inv hy,q.c.left_inv hx]
    exact contMDiffAt_iff_contDiffAt.mp (hf'.comp (d y,q.c x)
      (f := fun t : D × E => (d.symm t.1,q.c.symm t.2))
      ((h₁.comp (d y,q.c x) d₁).prodMk (h₂.comp (d y,q.c x) d₂)))
  have hd : ContMDiffAt IM IM ∞ d y := contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  have hc := q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)
  have hp := (hd.comp (y,x) contMDiffAt_fst).prodMk_space (hc.comp (y,x) contMDiffAt_snd)
  have hg := (partial_smooth hG (ContinuousLinearMap.inr ℝ B V)).comp_contMDiffAt
    (f := fun p : M × X => (d p.1,q.c p.2)) (x := (y,x)) hp
  apply hg.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (d.open_source.eventually_mem hy)]
    with p hp
  simp only [Function.comp_apply,G,d.left_inv hp]

/-- Smoothness of a family of vertical fields follows from the Hamiltonian
equation and joint smoothness of a family of primitives. -/
theorem hamiltonian_smooth {x : X} {y : M} {f : M × X → ℝ} {A : M × X → E}
    (hf : ContMDiffAt ((IM).prod IX) IR ∞ f (y,x))
    (ha : ∀ᶠ p in 𝓝 (y,x), Global.D E B P.f p.2 (A p) = 0 ∧
      MDifferentiableAt IX IR (fun t => f (p.1,t)) p.2 ∧
      ∀ v : E, Global.D E B P.f p.2 v = 0 →
        Global.D E ℝ (fun t => f (p.1,t)) p.2 v =
          -val (connectionTwo g H) p.2 ![A p,v]) :
    ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
      (fun p : M × X => (⟨p.2,A p⟩ : TangentBundle IX X)) (y,x) := by
  obtain ⟨q,hx⟩ := RelativeChart.cover P x
  obtain ⟨L,hL,hInv⟩ := dual_block P g H q hx
  let a (p : M × X) := (fderiv ℝ (fun v => f (p.1,q.c.symm v)) (q.c p.2)).comp
    (ContinuousLinearMap.inr ℝ B V)
  have h := vertical_derivative_smooth P q hx hf
  have hc : ContMDiffAt ((IM).prod IX) IX ∞ (fun p : M × X => q.c p.2) (y,x) :=
    (q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)).comp (y,x) contMDiffAt_snd
  have ht : ContMDiffAt ((IM).prod IX) IV ∞ (fun p : M × X => L (q.c p.2) (a p)) (y,x) :=
    (hL.comp_contMDiffAt (f := fun p : M × X => q.c p.2) (x := (y,x)) hc).clm_apply h
  let T (p : M × X) := (⟨q.c p.2, (0,L (q.c p.2) (a p))⟩ : TangentBundle IX E)
  have hT : ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞ T (y,x) := by
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hc,?_⟩
    simp only [T,trivializationAt_model_space_apply]
    exact contMDiffAt_const.prodMk_space ht
  have hi := q.inverse.contMDiffAt (q.c.open_target.mem_nhds (q.c.map_source hx))
  apply ((hi.contMDiffAt_tangentMap (X := T (y,x)) (m := ∞) (by simp)).comp _ hT).congr_of_eventuallyEq
  filter_upwards [ha,continuous_snd.continuousAt.eventually (q.c.open_source.eventually_mem hx)]
    with p hp hc
  refine congrArg₂ (fun (x : X) (v : E) => (⟨x,v⟩ : TangentBundle IX X)) (q.c.left_inv hc).symm ?_
  have hu : Global.D E B P.f (q.c.symm (q.c p.2)) (A p) = 0 := by
    rw [q.c.left_inv hc]
    exact hp.1
  refine hInv (q.c p.2) (q.c.map_source hc) ⟨A p,hu⟩ (a p) ?_
  intro v
  have hv := q.vertical _ (q.c.map_source hc) v
  have hd : MDifferentiableAt IX IR (fun t => f (p.1,t)) (q.c.symm (q.c p.2)) := by
    rw [q.c.left_inv hc]
    exact hp.2.1
  have he := mfderiv_comp _ hd (q.idiff _ (q.c.map_source hc))
  rw [mfderiv_eq_fderiv] at he
  have hD := DFunLike.congr_fun he (0,v)
  change a p v = -val (connectionTwo g H) (q.c.symm (q.c p.2))
    ![A p,Global.D E E q.c.symm (q.c p.2) (0,v)]
  refine hD.trans ?_
  change Global.D E ℝ (fun t => f (p.1,t)) (q.c.symm (q.c p.2))
    (Global.D E E q.c.symm (q.c p.2) (0,v)) = _
  rw [q.c.left_inv hc] at hv ⊢
  exact hp.2.2 _ hv

end NonlinearBKNMorphism.Subfibrations.Cartesian
