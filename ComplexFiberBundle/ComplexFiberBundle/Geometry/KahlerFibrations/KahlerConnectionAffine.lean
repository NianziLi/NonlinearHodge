import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerMetricLeviCivita
import Mathlib.Algebra.AddTorsor.Defs

/-! # The affine space of Kähler connections in a product chart -/

noncomputable section
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.KahlerParallel

open RelativeSymplectic

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The second component of a pure horizontal lift `(b, K b p)`. -/
abbrev LiftCoefficient (B V : Type*) [AddCommGroup B] [Module ℂ B]
    [AddCommGroup V] [Module ℂ V] :=
  B →ₗ[ℂ] (B × V → V)

/-- The relative Lie derivative along a constant horizontal direction,
evaluated on constant vertical vectors. -/
def horizontalMetricLie (g : B × V → Form V) (b : B) (K : B × V → V)
    (p : B × V) (u v : V) : ℝ :=
  fderiv ℝ g p (b,K p) u v +
    g p (fderiv ℝ K p (0,u)) v + g p u (fderiv ℝ K p (0,v))

/-- The Lie derivative of a vertical metric along a projectable field.
Both test fields are vertical, and the bracket is the ambient bracket. -/
def verticalMetricLie (g : B × V → Form V) (H : B × V → B × V)
    (U W : B × V → V) (p : B × V) : ℝ :=
  fderiv ℝ (fun q => g q (U q) (W q)) p (H p) -
    g p (VectorField.lieBracket ℝ H (fun q => (0,U q)) p).2 (W p) -
    g p (U p) (VectorField.lieBracket ℝ H (fun q => (0,W q)) p).2

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- Only the values of the two vertical test fields enter the Lie derivative. -/
theorem verticalMetricLie_eq {g : B × V → Form V} {H : B × V → B × V}
    {U W : B × V → V} {p : B × V} (hg : DifferentiableAt ℝ g p)
    (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p) :
    verticalMetricLie g H U W p = fderiv ℝ g p (H p) (U p) (W p) +
      g p (fderiv ℝ H p (0,U p)).2 (W p) + g p (U p) (fderiv ℝ H p (0,W p)).2 := by
  have dg : HasFDerivAt g (fderiv ℝ g p) p :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := g) (x := p) hg
  have ev := ((dg.clm_apply hU.hasFDerivAt).clm_apply hW.hasFDerivAt).fderiv
  have du := ((hasFDerivAt_const (0 : B) p).prodMk hU.hasFDerivAt).fderiv
  have dw := ((hasFDerivAt_const (0 : B) p).prodMk hW.hasFDerivAt).fderiv
  unfold verticalMetricLie VectorField.lieBracket
  rw [ev, du, dw]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.prod_apply, Prod.snd_sub, map_sub, ContinuousLinearMap.sub_apply]
  ring

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The coordinate expression is the Lie derivative along the actual
lift of a constant base direction. -/
theorem horizontalMetricLie_eq_lie (g : B × V → Form V) (b : B) (K : B × V → V)
    (p : B × V) (u v : V) (hg : DifferentiableAt ℝ g p)
    (hK : DifferentiableAt ℝ K p) :
    horizontalMetricLie g b K p u v =
      verticalMetricLie g (fun q => (b,K q)) (fun _ => u) (fun _ => v) p := by
  have lift := ((hasFDerivAt_const b p).prodMk hK.hasFDerivAt).fderiv
  rw [verticalMetricLie_eq hg (differentiableAt_const u) (differentiableAt_const v), lift]
  rfl

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- Changing the horizontal coefficient by a vertical field changes
the relative Lie derivative by that field's Lie derivative on the fiber. -/
theorem horizontalMetricLie_add (g : B × V → Form V) (b : B) {K D : B × V → V}
    (p : B × V) (u v : V) (hg : DifferentiableAt ℝ g p)
    (hK : DifferentiableAt ℝ K p) (hD : DifferentiableAt ℝ D p) :
    horizontalMetricLie g b (K + D) p u v = horizontalMetricLie g b K p u v +
      metricLie (fun z => g (p.1,z)) (fun z => D (p.1,z)) p.2 u v := by
  let j : V → B × V := fun z => (p.1,z)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ B V) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have hgj : HasFDerivAt g (fderiv ℝ g p) (j p.2) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := g) (x := p) hg
  have hDj : HasFDerivAt D (fderiv ℝ D p) (j p.2) := hD.hasFDerivAt
  have dg : HasFDerivAt (fun z => g (p.1,z))
      ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ B V)) p.2 :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := j) (g := g) p.2 hgj hj
  have dD : HasFDerivAt (fun z => D (p.1,z))
      ((fderiv ℝ D p).comp (ContinuousLinearMap.inr ℝ B V)) p.2 := hDj.comp p.2 hj
  have dgf : DifferentiableAt ℝ (fun z => g (p.1,z)) p.2 :=
    HasFDerivAt.differentiableAt (𝕜 := ℝ) (f := fun z => g (p.1,z)) (x := p.2) dg
  have dg' : fderiv ℝ (fun z => g (p.1,z)) p.2 =
      (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ B V) :=
    HasFDerivAt.fderiv (𝕜 := ℝ) (f := fun z => g (p.1,z)) (x := p.2) dg
  rw [metricLie, RelativeSymplectic.lieDerivative_eq dgf
    (differentiableAt_const u) (differentiableAt_const v)]
  have plus := (hK.hasFDerivAt.add hD.hasFDerivAt).fderiv
  change fderiv ℝ (K + D) p = _ at plus
  unfold horizontalMetricLie
  rw [plus, dg', dD.fderiv]
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.add_apply]
  rw [show (b,K p + D p) = (b,K p) + (0,D p) by simp]
  simp only [map_add, ContinuousLinearMap.add_apply, Prod.eta]
  ring

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- When testing preservation along the lift of a base vector field,
one may freeze that direction at the base point. -/
theorem verticalMetricLie_lift_eq (g : B × V → Form V) (K : B → B × V → V)
    (b : B → B) {U W : B × V → V} {p : B × V} (hg : DifferentiableAt ℝ g p)
    (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p)
    (hH : DifferentiableAt ℝ (fun q : B × V => (b q.1,K (b q.1) q)) p)
    (hK : DifferentiableAt ℝ (K (b p.1)) p) :
    verticalMetricLie g (fun q : B × V => (b q.1,K (b q.1) q)) U W p =
      horizontalMetricLie g (b p.1) (K (b p.1)) p (U p) (W p) := by
  let H : B × V → B × V := fun q => (b q.1,K (b q.1) q)
  let H₀ : B × V → B × V := fun q => (b p.1,K (b p.1) q)
  have hH₀ : HasFDerivAt H₀ (ContinuousLinearMap.prod 0 (fderiv ℝ (K (b p.1)) p)) p :=
    (hasFDerivAt_const (b p.1) p).prodMk hK.hasFDerivAt
  let j : V → B × V := fun z => (p.1,z)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ B V) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have d : HasFDerivAt H (fderiv ℝ H p) (j p.2) := hH.hasFDerivAt
  have d₀ : HasFDerivAt H₀ (ContinuousLinearMap.prod 0 (fderiv ℝ (K (b p.1)) p)) (j p.2) := hH₀
  have same (u : V) : (fderiv ℝ H p (0,u)).2 = fderiv ℝ (K (b p.1)) p (0,u) :=
    congrArg (fun A : V →L[ℝ] (B × V) => (A u).2)
      (((d.comp p.2 hj).fderiv).symm.trans ((d₀.comp p.2 hj).fderiv))
  change verticalMetricLie g H U W p = _
  rw [verticalMetricLie_eq hg hU hW, same, same]
  rfl

/-- Smooth, relatively holomorphic pure splittings preserving the given
fiber metric. Smoothness is tested on each constant direction. -/
def IsKahlerConnection (g : B × V → Form V) (K : LiftCoefficient B V) : Prop :=
  (∀ b, ContDiff ℝ ∞ (K b)) ∧
  (∀ b s, Differentiable ℂ (fun z => K b (s,z))) ∧
  (∀ b p u v, horizontalMetricLie g b (K b) p u v = 0)

omit [IsScalarTower ℝ ℂ V] in
/-- A Kähler connection preserves the vertical metric along any
differentiable lift of a base vector field. -/
theorem IsKahlerConnection.preservesVerticalMetric {g : B × V → Form V}
    {K : LiftCoefficient B V} (h : IsKahlerConnection g K) (b : B → B)
    {U W : B × V → V} {p : B × V} (hg : DifferentiableAt ℝ g p)
    (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p)
    (hH : DifferentiableAt ℝ (fun q : B × V => (b q.1,K (b q.1) q)) p) :
    verticalMetricLie g (fun q : B × V => (b q.1,K (b q.1) q)) U W p = 0 := by
  rw [verticalMetricLie_lift_eq g K b hg hU hW hH
    ((h.1 (b p.1)).differentiable (by simp) p)]
  exact h.2.2 _ _ _ _

/-- Smooth base one-forms with values in fields parallel along the fibers. -/
def IsParallelCorrection (g : B × V → Form V)
    (G : ∀ p : B × V, KahlerMetricAt (fun z => g (p.1,z)) p.2) (D : LiftCoefficient B V) : Prop :=
  (∀ b, ContDiff ℝ ∞ (D b)) ∧
  (∀ b p, covariantDerivative (G p) (fun z => D b (p.1,z)) = 0)

variable (g : B × V → Form V)
  (G : ∀ p : B × V, KahlerMetricAt (fun z => g (p.1,z)) p.2)
  (hg : Differentiable ℝ g)

/-- Smooth parallel corrections form a complex vector space. -/
def parallelCorrections : Submodule ℂ (LiftCoefficient B V) where
  carrier := {D | IsParallelCorrection g G D}
  zero_mem' := by
    refine ⟨fun _ => contDiff_const, fun b p => ?_⟩
    simp [covariantDerivative]
  add_mem' := by
    intro D E hD hE
    change IsParallelCorrection g G D at hD
    change IsParallelCorrection g G E at hE
    refine ⟨fun b => (hD.1 b).add (hE.1 b), fun b p => ?_⟩
    let X : V → V := fun z => D b (p.1,z)
    let Y : V → V := fun z => E b (p.1,z)
    have j := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
    have hX : DifferentiableAt ℝ X p.2 :=
      (((hD.1 b).differentiable (by simp)) (p.1,p.2)).comp p.2 j
    have hY : DifferentiableAt ℝ Y p.2 :=
      (((hE.1 b).differentiable (by simp)) (p.1,p.2)).comp p.2 j
    have plus := (hX.hasFDerivAt.add hY.hasFDerivAt).fderiv
    change fderiv ℝ (X + Y) p.2 = _ at plus
    change covariantDerivative (G p) (X + Y) = 0
    have sum : covariantDerivative (G p) (X + Y) =
        covariantDerivative (G p) X + covariantDerivative (G p) Y := by
      simp only [covariantDerivative, plus, Pi.add_apply, map_add]
      abel
    rw [sum, hD.2 b p, hE.2 b p, add_zero]
  smul_mem' := by
    intro c D hD
    change IsParallelCorrection g G D at hD
    have coeff (b : B) : (c • D) b = D (c • b) := by
      rw [LinearMap.smul_apply, map_smul]
    refine ⟨fun b => ?_, fun b p => ?_⟩
    · rw [coeff]
      exact hD.1 (c • b)
    · simp only [coeff]
      exact hD.2 (c • b) p

include hg

private theorem fiberCriterion (D : LiftCoefficient B V) (hD : ∀ b, ContDiff ℝ ∞ (D b))
    (b : B) (p : B × V) :
    covariantDerivative (G p) (fun z => D b (p.1,z)) = 0 ↔
      DifferentiableAt ℂ (fun z => D b (p.1,z)) p.2 ∧ ∀ u v,
        metricLie (fun z => g (p.1,z)) (fun z => D b (p.1,z)) p.2 u v = 0 ∧
        metricLie (fun z => g (p.1,z)) (fun z => D (Complex.I • b) (p.1,z)) p.2 u v = 0 := by
  have hj := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  have dg : DifferentiableAt ℝ g (p.1,p.2) := hg _
  have dgf : DifferentiableAt ℝ (fun z => g (p.1,z)) p.2 :=
    DifferentiableAt.comp (f := fun z => (p.1,z)) (g := g) p.2 dg hj
  have df := (hD b).differentiable (by simp)
  have dD : DifferentiableAt ℝ (D b) (p.1,p.2) := df _
  have rot : (fun z => D (Complex.I • b) (p.1,z)) =
      (fun z => Complex.I • D b (p.1,z)) := by
    funext z
    rw [map_smul]
    rfl
  rw [rot]
  exact parallel_iff_holomorphic_killing_pair (G p) dgf (dD.comp p.2 hj)

/-- Any two Kähler connections differ by a smooth base one-form with
values in parallel fiber fields. -/
theorem parallelCorrection_sub {K L : LiftCoefficient B V}
    (hK : IsKahlerConnection g K) (hL : IsKahlerConnection g L) :
    IsParallelCorrection g G (L - K) := by
  have smooth (b : B) : ContDiff ℝ ∞ ((L - K) b) := (hL.1 b).sub (hK.1 b)
  have killing (b : B) (p : B × V) (u v : V) :
      metricLie (fun z => g (p.1,z)) (fun z => (L - K) b (p.1,z)) p.2 u v = 0 := by
    have h := horizontalMetricLie_add g b (K := K b) (D := (L - K) b) p u v
      (hg p) ((hK.1 b).differentiable (by simp) p) ((smooth b).differentiable (by simp) p)
    have eq : K b + (L - K) b = L b := by
      rw [LinearMap.sub_apply, add_comm, sub_add_cancel]
    rw [eq,hL.2.2,hK.2.2,zero_add] at h
    exact h.symm
  refine ⟨smooth, fun b p => (fiberCriterion g G hg _ smooth b p).2
    ⟨?_, fun u v => ⟨killing b p u v, killing (Complex.I • b) p u v⟩⟩⟩
  exact ((hL.2.1 b p.1).sub (hK.2.1 b p.1)) p.2

/-- Adding a parallel correction preserves the Kähler connection equations. -/
theorem kahlerConnection_add {K D : LiftCoefficient B V}
    (hK : IsKahlerConnection g K) (hD : IsParallelCorrection g G D) :
    IsKahlerConnection g (K + D) := by
  refine ⟨fun b => (hK.1 b).add (hD.1 b),fun b s z => ?_,fun b p u v => ?_⟩
  · exact (hK.2.1 b s z).add ((fiberCriterion g G hg _ hD.1 b (s,z)).1 (hD.2 b (s,z))).1
  · rw [LinearMap.add_apply, horizontalMetricLie_add g b p u v (hg p)
      ((hK.1 b).differentiable (by simp) p) ((hD.1 b).differentiable (by simp) p)]
    have h := ((fiberCriterion g G hg _ hD.1 b p).1 (hD.2 b p)).2 u v
    rw [hK.2.2, h.1, add_zero]

/-- Lemma 4.9 on a holomorphic product chart. Choosing a reference
Kähler connection identifies all such connections with the parallel
corrections, by subtraction and translation. -/
def kahlerConnectionsEquiv (K : {K : LiftCoefficient B V // IsKahlerConnection g K}) :
    {L : LiftCoefficient B V // IsKahlerConnection g L} ≃
      {D : LiftCoefficient B V // IsParallelCorrection g G D} where
  toFun L := ⟨L.val - K.val, parallelCorrection_sub g G hg K.property L.property⟩
  invFun D := ⟨K.val + D.val, kahlerConnection_add g G hg K.property D.property⟩
  left_inv L := Subtype.ext (add_sub_cancel K.val L.val)
  right_inv D := Subtype.ext (add_sub_cancel_left K.val D.val)

/-- Whenever the space of Kähler connections is nonempty, translation
by parallel corrections and subtraction of connections give its affine
space structure over the complex vector space of parallel corrections. -/
def kahlerConnectionsTorsor [Nonempty {K : LiftCoefficient B V // IsKahlerConnection g K}] :
    AddTorsor (parallelCorrections g G) {K : LiftCoefficient B V // IsKahlerConnection g K} where
  vadd D K := ⟨K.val + D.val, kahlerConnection_add g G hg K.property D.property⟩
  vsub L K := ⟨L.val - K.val, parallelCorrection_sub g G hg K.property L.property⟩
  zero_vadd K := Subtype.ext (add_zero K.val)
  add_vadd D E K := Subtype.ext (by
    change K.val + (D.val + E.val) = (K.val + E.val) + D.val
    rw [← add_assoc, add_right_comm])
  vsub_vadd' L K := Subtype.ext (add_sub_cancel K.val L.val)
  vadd_vsub' D K := Subtype.ext (add_sub_cancel_left K.val D.val)

/-- The defining equations of a differentiable fiberwise Kähler metric
in a holomorphic product chart. -/
structure FiberKahlerMetric (g : B × V → Form V) : Prop where
  differentiable : Differentiable ℝ g
  symmetric : ∀ p u v, g p u v = g p v u
  hermitian : ∀ p u v, g p (Complex.I • u) (Complex.I • v) = g p u v
  positive : ∀ p (v : V), v ≠ 0 → 0 < g p v v
  closed : ∀ p : B × V, ∀ a u v,
    RelativeSymplectic.exterior (kahlerForm (fun z => g (p.1,z))) p.2 a u v = 0

/-- The fiber connection in the metric's holomorphic coordinates. -/
def FiberKahlerMetric.leviCivita [FiniteDimensional ℝ V] {g : B × V → Form V}
    (h : FiberKahlerMetric g) (p : B × V) : KahlerMetricAt (fun z => g (p.1,z)) p.2 := by
  have d : DifferentiableAt ℝ g (p.1,p.2) := h.differentiable _
  have j := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  have df : DifferentiableAt ℝ (fun z => g (p.1,z)) p.2 :=
    DifferentiableAt.comp (f := fun z => (p.1,z)) (g := g) p.2 d j
  exact KahlerMetricAt.ofClosed df
    (Filter.Eventually.of_forall fun z => h.symmetric (p.1,z))
    (Filter.Eventually.of_forall fun z => h.hermitian (p.1,z))
    (h.positive p) (h.closed p)

/-- Lemma 4.9 in a holomorphic product, using the Levi-Civita
connection constructed directly from the fiberwise Kähler metric. -/
def FiberKahlerMetric.connectionTorsor [FiniteDimensional ℝ V] {g : B × V → Form V}
    (h : FiberKahlerMetric g) [Nonempty {K : LiftCoefficient B V // IsKahlerConnection g K}] :
    AddTorsor (parallelCorrections g h.leviCivita) {K : LiftCoefficient B V // IsKahlerConnection g K} :=
  kahlerConnectionsTorsor g h.leviCivita h.differentiable

end NonlinearHodge.PaperGeometry.KahlerParallel
