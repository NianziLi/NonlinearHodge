import NonlinearBKNMorphism.Geometry.Linearization.GlobalSecond

/-!
# Tensoriality of the descended second derivative

The two type tags control the two scalar actions. A scalar in an
antiholomorphic slot acts by its conjugate. We obtain the required
linearity of the nonlinear lift from the defining quotient, including
in the fiber neighborhood where its vertical derivative is computed.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- Scalar action on a slot of type (1,0) or (0,1). -/
def twist (p : Bool) : ℂ →+* ℂ := if p then RingHom.id ℂ else starRingEnd ℂ

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complex coordinate of a complexified tangent vector. -/
def reader (L : E →ₗ[ℝ] W) : CVec E →ₗ[ℂ] W where
  toFun := readCoord L
  map_add' := by
    intro a b
    simp [readCoord, smul_add]
    abel
  map_smul' := by
    intro r a
    have cv (t : ℝ) (w : W) : t • w = (t : ℂ) • w :=
      (IsScalarTower.algebraMap_smul ℂ t w).symm
    have h (v w : W) :
        (r.re : ℂ) • v - (r.im : ℂ) • w +
          Complex.I • ((r.re : ℂ) • w + (r.im : ℂ) • v) =
        r • (v + Complex.I • w) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm Complex.I, mul_comm Complex.I]
      conv_rhs => rw [← Complex.re_add_im r]
      simp only [add_smul, smul_smul, add_mul, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_smul]
      abel
    change readCoord L (r • a) = r • readCoord L a
    simp only [readCoord, vr_smul, vi_smul, map_add, map_sub, map_smul, cv, h]
    rw [smul_comm]

omit [FiniteDimensional ℂ B] in
private theorem complex_smul (L : B →L[ℝ] B)
    (hI : ∀ a, L (Complex.I • a) = Complex.I • L a) (r : ℂ) (a : B) :
    L (r • a) = r • L a := by
  have cv (t : ℝ) (b : B) : (t : ℂ) • b = t • b := IsScalarTower.algebraMap_smul ℂ t b
  rw [← Complex.re_add_im r, add_smul, add_smul, mul_smul, mul_smul, cv, cv, cv, cv,
    map_add, map_smul, map_smul, hI]

omit [FiniteDimensional ℂ B] in
private theorem delta_smul_dir (f : B → W) (p : Bool) (t b : B) (r : ℂ) :
    delta p f t (r • b) = twist p r • delta p f t b := by
  let L := reader (fderiv ℝ f t).toLinearMap
  have e (c : B) : delta p f t c =
      if p then L (holomorphicInclusion c) else L (baseBar c).val := by
    cases p
    · rfl
    · change _ = (2 : ℂ)⁻¹ • (fderiv ℝ f t c + Complex.I • fderiv ℝ f t (-(Complex.I • c)))
      rw [map_neg, smul_neg, ← sub_eq_add_neg]
      rfl
  rw [e, e]
  cases p
  · simp [twist]
  · simp [twist]

end

variable {x₀ : B} {z₀ : W} {G H H' J : B × W → W}

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ W] in
private theorem delta_add_dir (f : B → W) (p : Bool) (t b c : B) :
    delta p f t (b+c) = delta p f t b + delta p f t c := by
  rw [delta, smul_add, map_add, map_add, splitC_add]
  rfl

omit [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ W] in
theorem curvature_add (p q : Bool) (b c d : B)
    (hH : RelativeAt H (x₀,z₀)) (hJ : RelativeAt J (x₀,z₀))
    (e : H' =ᶠ[𝓝 (x₀,z₀)] fun y => H y + J y) :
    chartCurvature p q G H' (x₀,z₀) b (c+d) =
      chartCurvature p q G H (x₀,z₀) b c + chartCurvature p q G J (x₀,z₀) b d := by
  have dh : DifferentiableAt ℝ (fun y => H (y,z₀)) x₀ :=
    hH.real.comp x₀ (f := fun y => (y,z₀)) (differentiableAt_id.prodMk (differentiableAt_const z₀))
  have dj : DifferentiableAt ℝ (fun y => J (y,z₀)) x₀ :=
    hJ.real.comp x₀ (f := fun y => (y,z₀)) (differentiableAt_id.prodMk (differentiableAt_const z₀))
  have eb : (fun y => H' (y,z₀)) =ᶠ[𝓝 x₀] fun y => H (y,z₀) + J (y,z₀) :=
    (continuousAt_id.prodMk continuousAt_const).eventually e
  have ev : (fun z => H' (x₀,z)) =ᶠ[𝓝 z₀] fun z => H (x₀,z) + J (x₀,z) :=
    (continuousAt_const.prodMk continuousAt_id).eventually e
  have es : delta p (fun y => H' (y,z₀)) x₀ b =
      delta p (fun y => H (y,z₀)) x₀ b + delta p (fun y => J (y,z₀)) x₀ b := by
    rw [delta, eb.fderiv_eq, (dh.hasFDerivAt.fun_add dj.hasFDerivAt).fderiv,
      add_apply, add_apply, splitC_add]
    rfl
  dsimp only [chartCurvature, fieldBracket]
  rw [es, delta_add_dir, ev.fderiv_eq (𝕜 := ℂ),
    (hH.fiber.hasFDerivAt.fun_add hJ.fiber.hasFDerivAt).fderiv, e.eq_of_nhds, add_apply, map_add]
  abel

omit [FiniteDimensional ℂ B] in
theorem curvature_smul (p q : Bool) (b c : B) (r : ℂ)
    (hH : RelativeAt H (x₀,z₀)) (e : H' =ᶠ[𝓝 (x₀,z₀)] fun y => twist q r • H y) :
    chartCurvature p q G H' (x₀,z₀) b (r • c) =
      twist q r • chartCurvature p q G H (x₀,z₀) b c := by
  have dh : DifferentiableAt ℝ (fun y => H (y,z₀)) x₀ :=
    hH.real.comp x₀ (f := fun y => (y,z₀)) (differentiableAt_id.prodMk (differentiableAt_const z₀))
  have eb : (fun y => H' (y,z₀)) =ᶠ[𝓝 x₀] fun y => twist q r • H (y,z₀) :=
    (continuousAt_id.prodMk continuousAt_const).eventually e
  have ev : (fun z => H' (x₀,z)) =ᶠ[𝓝 z₀] fun z => twist q r • H (x₀,z) :=
    (continuousAt_const.prodMk continuousAt_id).eventually e
  have es : delta p (fun y => H' (y,z₀)) x₀ b =
      twist q r • delta p (fun y => H (y,z₀)) x₀ b := by
    rw [delta, eb.fderiv_eq, show fderiv ℝ (fun y => twist q r • H (y,z₀)) x₀ = _ from
      (dh.hasFDerivAt.const_smul (twist q r)).fderiv, smul_apply, smul_apply]
    exact splitC_map (twist q r • (LinearMap.id : W →ₗ[ℂ] W)) p
      (fderiv ℝ (fun y => H (y,z₀)) x₀ b) (fderiv ℝ (fun y => H (y,z₀)) x₀ (Complex.I • b))
  dsimp only [chartCurvature, fieldBracket]
  rw [es, delta_smul_dir, ev.fderiv_eq (𝕜 := ℂ),
    show fderiv ℂ (fun z => twist q r • H (x₀,z)) z₀ = _ from
      (hH.fiber.hasFDerivAt.const_smul (twist q r)).fderiv, e.eq_of_nhds, smul_apply, map_smul,
    smul_add, smul_sub, smul_sub]

omit [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ W] in
theorem curvature_swap (p q : Bool) (b c : B) :
    chartCurvature p q G H (x₀,z₀) b c = -chartCurvature q p H G (x₀,z₀) c b := by
  unfold chartCurvature fieldBracket
  abel

variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)
  (A : AlmostConnection P) (D : QuotientDbar P)


/-- Contracting the quotient splitting against one base vector. -/
def liftClass (p : Bool) (x : X) (b : B) : RelativeQuotient P x :=
  if p then almostLift P A x b else dbarLift P D x (baseBar b)

theorem class_eq (p : Bool) (x : X) (b : B) :
    (P.T01 x).mkQ (representative P A D p x b) = liftClass P A D p x b := by
  cases p <;> exact Classical.choose_spec ((P.T01 x).mkQ_surjective _)

variable {P} {g : X → W} {k : B × W → X} {e : B → S} {y : B × W}

/-- Quotient representatives need not themselves be linear. The coordinate
functions are linear with the prescribed type because the chart kills T01. -/
theorem coefficient_linear (hv : VerticalCR P g (k y))
    (he : ∀ b, baseD e y.1 (Complex.I • b) = Complex.I • baseD e y.1 b)
    (p : Bool) (b c : B) (r : ℂ) :
    coefficient P A D p e g k (b+c) y =
      coefficient P A D p e g k b y + coefficient P A D p e g k c y ∧
    coefficient P A D p e g k (r • c) y = twist p r • coefficient P A D p e g k c y := by
  let L := reader (fiberComponentD B V g (k y))
  let R := fun v => representative P A D p (k y) (baseD e y.1 v)
  have read (a a' : ComplexTangent B V (k y)) (ha : (P.T01 (k y)).mkQ a =
      (P.T01 (k y)).mkQ a') : L a = L a' :=
    read_same _ (P.J (k y)) (P.square (k y)) _ hv a a'
      ((quotient_eq_iff _ _ _).mp ha)
  change L (R (b+c)) = L (R b) + L (R c) ∧ L (R (r • c)) = twist p r • L (R c)
  rw [← map_add, ← map_smul]
  constructor
  · apply read
    unfold R
    rw [map_add (P.T01 (k y)).mkQ, class_eq, class_eq, class_eq, map_add]
    cases p <;> simp [liftClass]
  · apply read
    unfold R
    rw [map_smul (P.T01 (k y)).mkQ, class_eq, class_eq, complex_smul _ he]
    cases p <;> simp [liftClass, twist]

namespace Charts

variable {u A D} {ι : Type*} (F : Charts P u A D ι W) {i : ι} {s : S}

/-- The coordinate is holomorphic on the fibers near the graph, including
where we differentiate the lifted fields. -/
def FiberCharts : Prop :=
  ∀ i s, s ∈ F.dom i → ∀ᶠ y in 𝓝 (F.coord i s,F.U i (F.coord i s)),
    VerticalCR P (F.g i) (F.k i y)

variable (hv : F.FiberCharts) (hi : s ∈ F.dom i)

include hv hi in
theorem lift_linear (p : Bool) (b c : B) (r : ℂ) :
    ∀ᶠ y in 𝓝 (F.coord i s,F.U i (F.coord i s)),
      F.lift i p (b+c) y = F.lift i p b y + F.lift i p c y ∧
      F.lift i p (r • c) y = twist p r • F.lift i p c y := by
  filter_upwards [hv i s hi, continuousAt_fst.eventually (F.adapted_near hi)] with y hy ha
  exact coefficient_linear A D hy ha.complex p b c r

include hv hi in
theorem tensor_right (p q : Bool) (b c d : B) (r : ℂ) :
    F.curvature i p q b (c+d) (F.coord i s) =
      F.curvature i p q b c (F.coord i s) + F.curvature i p q b d (F.coord i s) ∧
    F.curvature i p q b (r • d) (F.coord i s) =
      twist q r • F.curvature i p q b d (F.coord i s) := by
  have e := F.lift_linear hv hi q c d r
  exact ⟨curvature_add p q b c d (F.rel i s hi q c) (F.rel i s hi q d)
    (e.mono fun _ h => h.1), curvature_smul p q b d r (F.rel i s hi q d)
    (e.mono fun _ h => h.2)⟩

omit [IsScalarTower ℝ ℂ W] in
theorem swap (i : ι) (t : B) (p q : Bool) (b c : B) :
    F.curvature i p q b c t = -F.curvature i q p c b t :=
  curvature_swap _ _ _ _

include hv hi in
theorem tensor_left (p q : Bool) (b c d : B) (r : ℂ) :
    F.curvature i p q (b+c) d (F.coord i s) =
      F.curvature i p q b d (F.coord i s) + F.curvature i p q c d (F.coord i s) ∧
    F.curvature i p q (r • c) d (F.coord i s) =
      twist p r • F.curvature i p q c d (F.coord i s) := by
  obtain ⟨h₁,h₂⟩ := F.tensor_right hv hi q p d b c r
  rw [F.swap _ _ p q (b+c), h₁, F.swap _ _ p q b, F.swap _ _ p q c,
    F.swap _ _ p q (r • c), h₂, smul_neg, neg_add]
  exact ⟨rfl,rfl⟩

/-- Bidegree (p,q) on the two contracted base directions. -/
abbrev TypedTensor (P : ComplexFiberBundleOver B V X S Y) (u : SmoothSection B V P.f)
    (p q : Bool) := ∀ s : S, B →ₛₗ[twist p] B →ₛₗ[twist q] P.T10 (u.map s)

private def globalPair (p q : Bool) :=
  Classical.choose (F.global_second_derivative p q).exists

private theorem globalPair_spec (p q : Bool) :
    F.RepresentsSecond p q (F.globalPair p q).1 ∧
    F.RepresentsCurvature p q (F.globalPair p q).2 ∧
    (F.globalPair p q).1 = -(F.globalPair p q).2 :=
  Classical.choose_spec (F.global_second_derivative p q).exists

/-- The descended restriction of the curvature as a genuine typed tensor. -/
def curvatureTensor (hv : F.FiberCharts) (p q : Bool) : TypedTensor P u p q := by
  intro s
  let i := Classical.choose (F.cover s)
  have hi : s ∈ F.dom i := Classical.choose_spec (F.cover s)
  let L := F.frame i s hi
  let T := F.baseFrame i s hi
  have h (b c : B) : L ((F.globalPair p q).2 s b c) = F.curvature i p q (T b) (T c) (F.coord i s) :=
    (F.globalPair_spec p q).2.1 i s hi b c
  exact {
    toFun := fun b => {
      toFun := (F.globalPair p q).2 s b
      map_add' := by
        intro c d
        apply L.injective
        rw [map_add, h, h, h, map_add, (F.tensor_right hv hi p q (T b) (T c) (T d) 0).1]
      map_smul' := by
        intro a c
        apply L.injective
        rw [map_smul, h, h, map_smul, (F.tensor_right hv hi p q (T b) 0 (T c) a).2] }
    map_add' := by
      intro b c
      ext d : 1
      apply L.injective
      change L ((F.globalPair p q).2 s (b+c) d) = L ((F.globalPair p q).2 s b d +
        (F.globalPair p q).2 s c d)
      rw [map_add, h, h, h, map_add, (F.tensor_left hv hi p q (T b) (T c) (T d) 0).1]
    map_smul' := by
      intro a b
      ext c : 1
      apply L.injective
      change L ((F.globalPair p q).2 s (a • b) c) = L (twist p a • (F.globalPair p q).2 s b c)
      rw [map_smul, h, h, map_smul, (F.tensor_left hv hi p q 0 (T b) (T c) a).2] }

/-- The covariant exterior derivative, using the tensoriality of the
restriction to give its two arguments the correct scalar actions. -/
def secondTensor (hv : F.FiberCharts) (p q : Bool) : TypedTensor P u p q :=
  -F.curvatureTensor hv p q

theorem curvatureTensor_read (p q : Bool) :
    F.RepresentsCurvature p q (fun s b c => F.curvatureTensor hv p q s b c) :=
  (F.globalPair_spec p q).2.1

theorem secondTensor_read (p q : Bool) :
    F.RepresentsSecond p q (fun s b c => F.secondTensor hv p q s b c) := by
  have h := (F.globalPair_spec p q).1
  rw [(F.globalPair_spec p q).2.2] at h
  exact h

theorem curvatureTensor_swap (p q : Bool) (s : S) (b c : B) :
    F.curvatureTensor hv p q s b c = -F.curvatureTensor hv q p s c b := by
  obtain ⟨i,hi⟩ := F.cover s
  apply (F.frame i s hi).injective
  rw [map_neg, F.curvatureTensor_read hv p q i s hi, F.curvatureTensor_read hv q p i s hi,
    F.swap]

theorem secondTensor_swap (p q : Bool) (s : S) (b c : B) :
    F.secondTensor hv p q s b c = -F.secondTensor hv q p s c b := by
  exact congrArg Neg.neg (F.curvatureTensor_swap hv p q s b c)

end Charts

end NonlinearBKNMorphism.Linearization.Curved
