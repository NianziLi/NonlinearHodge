import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

/-!
# Restricting a smooth closed two-form to a fiberwise Kähler metric

Pullback by the inverse product chart gives a jointly smooth family
of coefficients. The exterior derivative on three vertical vectors
supplies the cyclic sum for every representative of these coefficients.
Evaluating it on an orthogonal lift and two vertical vectors proves
preservation by the connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.RestrictedMetric

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

open private reverse from NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (Ω : Subfibrations.TwoForm (B × V) X)

local notation "E" => B × V

/-- Restriction of a coordinate two-form to the two fiber slots. -/
private def restrictSlots : Coupling.TwoForm E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ := by
  let f : Coupling.TwoForm E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := bilinear
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro a b h
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    exact congrArg (fun m => m (v 0) (v 1)) h
  let _ : FiniteDimensional ℝ (Coupling.TwoForm E) := by
    exact FiniteDimensional.of_injective (V₂ := E →ₗ[ℝ] E →ₗ[ℝ] ℝ) f hi
  let g (a : Coupling.TwoForm E) := (f a).compl₁₂
    (LinearMap.inr ℝ B V) (LinearMap.inr ℝ B V)
  let L : Coupling.TwoForm E →ₗ[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    { toFun := fun a =>
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (g a)).toContinuousLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) («E» := Coupling.TwoForm E)
    (F' := V →L[ℝ] V →L[ℝ] ℝ) L

private def relativePair (x : X) :
    verticalSpace B V P.f x →ₗ[ℝ] verticalSpace B V P.f x →ₗ[ℝ] ℝ :=
  (bilinear (val Ω x)).compl₁₂ (verticalSpace B V P.f x).subtype
    (verticalSpace B V P.f x).subtype

private theorem relativePair_regular (hΩ : Subfibrations.SmoothTwo Ω) (q : RelativeChart P) :
    SmoothProductCoefficients P (relativePair P Ω) q.U q.e q.a q.b
      (fun y => restrictSlots (B := B) (V := V) (plot Ω q.c.symm y)) := by
  intro x hu ha hb
  have he : x ∈ q.e.source := by rw [q.tr.source_eq]; exact hu
  have hx : x ∈ q.c.source :=
    ⟨he,(q.tr.over_base _ he).symm ▸ ha,hb⟩
  have hω := (regularity_plot hΩ q.c.open_target q.inverse).1.contDiffAt
    (q.c.open_target.mem_nhds (q.c.map_source hx))
  dsimp only
  rw [← q.read x hx]
  have hL : ContDiff ℝ ∞ (restrictSlots (B := B) (V := V)) := ContinuousLinearMap.contDiff _
  refine ⟨hL.contDiffAt.comp _ hω,?_⟩
  intro u v
  have hr (t : verticalSpace B V P.f x) :
      D E E q.c.symm (q.c x) (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x t.val) = t.val := by
    have h : (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x t.val) =
        D E E q.c x t.val := by
      refine Prod.ext ?_ (q.snd x hx t.val).symm
      exact ((q.fst x hx t.val).trans ((congrArg (D B B (chartAt B q.a) (P.f x))
        (show D E B P.f x t.val = 0 from t.property)).trans (map_zero _))).symm
    rw [h]
    exact reverse hx (q.fd x hx) (q.idiff _ (q.c.map_source hx)) t.val
  change val Ω x ![u.val,v.val] = plot Ω q.c.symm (q.c x)
    ![(0,D E V (fun z => (chartAt V q.b) (q.e z).2) x u.val),
      (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x v.val)]
  erw [plot_eval,hr u,hr v,q.c.left_inv hx]

private def relativeForm (hΩ : Subfibrations.SmoothTwo Ω)
    (ht : ∀ x (v w : verticalSpace B V P.f x),
      val Ω x ![(P.J x v).val,(P.J x w).val] = val Ω x ![v.val,w.val]) :
    SmoothRelativeOneOneForm P where
  form := relativePair P Ω
  alternating x r := bilinear_isAlt (val Ω x) r.val
  invariant := ht
  smooth U e h a b := ⟨_,relativePair_regular P Ω hΩ ⟨U,e,h,a,b⟩⟩

omit [FiniteDimensional ℝ B] in
private theorem coefficient_eq (q : RelativeChart P)
    {A : E → V →L[ℝ] V →L[ℝ] ℝ}
    (ha : SmoothProductCoefficients P (relativePair P Ω) q.U q.e q.a q.b A)
    (y : E) (hy : y ∈ q.c.target) (u v : V) :
    plot Ω q.c.symm y ![(0,u),(0,v)] = A y u v := by
  let x := q.c.symm y
  have hx := q.c.map_target hy
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  let vert (z : V) : verticalSpace B V P.f x :=
    ⟨D E E q.c.symm y (0,z), q.vertical y hy z⟩
  have h := ha x hs (q.maps x hx) hx.2.2
  dsimp only at h
  rw [← q.read x hx] at h
  have he := h.2 (vert u) (vert v)
  erw [← q.snd x hx (vert u).val, ← q.snd x hx (vert v).val] at he
  change val Ω (q.c.symm y) ![D E E q.c.symm y (0,u),D E E q.c.symm y (0,v)] =
    A (q.c (q.c.symm y)) (D E E q.c (q.c.symm y) (D E E q.c.symm y (0,u))).2
      (D E E q.c (q.c.symm y) (D E E q.c.symm y (0,v))).2 at he
  rw [q.c.right_inv hy,q.direct y hy,q.direct y hy] at he
  rw [plot_eval]
  exact he

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
private theorem cyclic {W : E → Coupling.TwoForm E}
    {A : E → V →L[ℝ] V →L[ℝ] ℝ} {s : B} {z : V}
    (hw : DifferentiableAt ℝ W (s,z)) (hc : extDeriv W (s,z) = 0)
    (ha : ContDiffAt ℝ ∞ A (s,z))
    (he : ∀ᶠ y in 𝓝 (s,z), ∀ a b : V, W y ![(0,a),(0,b)] = A y a b) :
    let F := fun y => A (s,y)
    ContDiffAt ℝ ∞ F z ∧ ∀ i j k : V,
      fderiv ℝ F z i j k + fderiv ℝ F z j k i + fderiv ℝ F z k i j = 0 := by
  let F := fun y => A (s,y)
  let p := fun y : V => (s,y)
  have hp : HasFDerivAt p (ContinuousLinearMap.inr ℝ B V) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have hf : ContDiffAt ℝ ∞ F z := ha.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have eval (a b d : V) :
      fderiv ℝ (fun y => W y ![(0,b),(0,d)]) (s,z) (0,a) = fderiv ℝ F z a b d := by
    let L : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) b)
    let K := ContinuousAlternatingMap.apply ℝ E ℝ ![((0 : B),b),((0 : B),d)]
    have h : (K ∘ W) ∘ p =ᶠ[𝓝 z] L ∘ F :=
      (hp.continuousAt.eventually he).mono fun _ hy => hy b d
    have hL : HasFDerivAt L L (F z) := ContinuousLinearMap.hasFDerivAt _
    have hd := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (K.differentiableAt.comp _ hw) hp.differentiableAt, hp.fderiv,
      fderiv_comp z L.differentiableAt (hf.differentiableAt (by simp)), hL.fderiv] at hd
    exact DFunLike.congr_fun hd a
  refine ⟨hf,?_⟩
  intro i j k
  have h := extDeriv_constant_triple _ hw (0,i) (0,j) (0,k)
  have hs : (fun y => W y ![(0,i),(0,k)]) = -(fun y => W y ![(0,k),(0,i)]) :=
    funext fun y => swap_two _ _ _
  rw [hc, hs, fderiv_neg, neg_apply, sub_neg_eq_add, eval, eval, eval] at h
  exact h.symm

/-- A fiberwise Kähler metric in Definition 4.2, constructed from a total
closed two-form with positive and complex-invariant vertical restriction. -/
def fiberMetric (hΩ : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (ht : ∀ x (v w : verticalSpace B V P.f x),
      val Ω x ![(P.J x v).val,(P.J x w).val] = val Ω x ![v.val,w.val])
    (hp : ∀ x (v : verticalSpace B V P.f x), v ≠ 0 →
      0 < val Ω x ![v.val,(P.J x v).val]) :
    FiberwiseKahlerMetric P where
  omegaRel := relativeForm P Ω hΩ ht
  kahler := by
    intro s x
    refine ⟨hp x.val,?_⟩
    intro U e tr hs a b ha hb A hA
    let q : RelativeChart P := ⟨U,e,tr,a,b⟩
    have hx : x.val ∈ e.source := by
      rw [tr.source_eq, Set.mem_preimage,x.property]
      exact hs
    have hx' : x.val ∈ q.c.source := by
      have h : (e x.val).1 ∈ (chartAt B a).source := by
        rw [tr.over_base _ hx,x.property]
        exact ha
      exact ⟨hx,h,hb⟩
    have hs' : P.f x.val ∈ U := by rw [x.property]; exact hs
    have he := (hA x.val hs' (q.maps _ hx') hb).1
    rw [x.property] at he
    let z := ((chartAt B a) s,(chartAt V b) (e x.val).2)
    have hz : z ∈ q.c.target := by
      have h := q.c.map_source hx'
      rw [q.read _ hx',x.property] at h
      exact h
    have hω := regularity_plot hΩ q.c.open_target q.inverse
    exact cyclic ((hω.1.contDiffAt (q.c.open_target.mem_nhds hz)).differentiableAt (by simp))
      (hω.2 hc z hz) he ((q.c.open_target.eventually_mem hz).mono
        fun y hy => coefficient_eq P Ω q hA y hy)

/-- Cartan's formula for an orthogonal connection in every smooth
trivialization, in the normalization used by the graph criterion. -/
theorem preserves_of_closed {g : FiberwiseKahlerMetric P}
    {H : Sections.RealConnection B V P.f}
    (hΩ : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (ind : Bochner.Induces g H (fun x => bilinear (val Ω x))) :
    PreservesFiberForm g H := by
  intro q A ha y hy r v w
  have hω := regularity_plot hΩ q.c.open_target q.inverse
  have hd := (q.coefficients ha _ (q.c.map_target hy)).1
  rw [q.c.right_inv hy] at hd
  refine (lifted_cartan y (plot Ω q.c.symm) A (q.lifted H r) r
    ((hω.1.contDiffAt (q.c.open_target.mem_nhds hy)).differentiableAt (by simp))
    (hd.differentiableAt (by simp))
    (H.mixed_lift_differentiable q.c q.forward q.inverse _ hy (r,0))
    ?_ ?_ ((q.c.open_target.eventually_mem hy).mono fun _ hz => q.projected H _ hz r)
    v w).symm.trans ?_
  · filter_upwards [q.c.open_target.eventually_mem hy] with z hz
    intro a b
    let vert (d : V) : verticalSpace B V P.f (q.c.symm z) :=
      ⟨D E E q.c.symm z (0,d), q.vertical z hz d⟩
    have e := (ind.restricts _ (vert a) (vert b)).trans
      ((q.coefficients ha _ (q.c.map_target hz)).2 (vert a) (vert b))
    change val Ω (q.c.symm z) ![D E E q.c.symm z (0,a),D E E q.c.symm z (0,b)] =
      A (q.c (q.c.symm z)) (D E E q.c (q.c.symm z) (D E E q.c.symm z (0,a))).2
        (D E E q.c (q.c.symm z) (D E E q.c.symm z (0,b))).2 at e
    rw [q.c.right_inv hz,q.direct z hz,q.direct z hz] at e
    rw [plot_eval]
    exact e
  · filter_upwards [q.c.open_target.eventually_mem hy] with z hz
    intro a
    let t := D E B P.f (q.c.symm z) (D E E q.c.symm z (r,0))
    have he : D E E q.c.symm z (q.lifted H r z) = H.lift (q.c.symm z) t := by
      have h := reverse (q.c.map_target hz) (q.fd _ (q.c.map_target hz))
        (q.idiff _ (q.c.map_source (q.c.map_target hz))) (H.lift (q.c.symm z) t)
      rw [q.c.right_inv hz] at h
      exact h
    rw [plot_eval,he]
    exact ind.orthogonal _ t ⟨_,q.vertical z hz a⟩
  · rw [hω.2 hc y hy]
    rfl

end NonlinearBKNMorphism.Subfibrations.RestrictedMetric
