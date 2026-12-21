import NonlinearBKNMorphism.Geometry.Linearization.CurvedOverlap
import NonlinearBKNMorphism.Geometry.Sections.SectionChart
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.DifferentiableColumns

/-!
# Descent of the second derivative on the pullback vertical tangent

The chart transitions concern coordinates and the original fiber connection.
First the quotient representatives give the nonlinear lift law. Changing a
base direction in a covariant derivative then produces a Hessian of the
holomorphic base transition. Antisymmetrization cancels this last term.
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
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)
  (A : AlmostConnection P) (D : QuotientDbar P)

/-- Coordinate change at a point of a fiber, before choosing either
splitting. The base parameter t corresponds to the point e t. -/
structure FiberChange (d : S → B) (e : B → S) (g g' : X → W)
    (K : B × W → W) (t : B) (z : W) (x : X) : Prop where
  point : P.f x = e t
  value : g x = z
  inv : d ∘ e =ᶠ[𝓝 t] id
  hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) d (e t)
  he : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e t
  complex : ∀ b, baseD e t (Complex.I • b) = Complex.I • baseD e t b
  hg : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) g x
  transition : g' =ᶠ[𝓝 x] K ∘ (fun y => (d (P.f y), g y))
  rel : RelativeAt K (t,z)

variable {P} {d : S → B} {e e' : B → S} {g g' : X → W}
    {K : B × W → W} {t : B} {z₀ : W} {x : X}

/-- Differentiate the actual change of fiber coordinates. -/
theorem FiberChange.differential (h : FiberChange P d e g g' K t z₀ x)
    (a : RealT B V x) (b : B)
    (ha : bundleD (B := B) (V := V) P.f x a = baseD e t b) :
    fiberComponentD B V g' x a = fderiv ℝ K (t,z₀) (b,fiberComponentD B V g x a) := by
  have hd := h.hd
  rw [← h.point] at hd
  have df := (P.smooth x).mdifferentiableAt (by simp)
  have db := hd.comp x df
  let l : X → B × W := fun y => (d (P.f y),g y)
  have eq : l x = (t,z₀) := Prod.ext (by
    change d (P.f x) = t
    rw [h.point]
    exact h.inv.eq_of_nhds) h.value
  have dl := db.prodMk_space h.hg
  have dK : MDifferentiableAt 𝓘(ℝ,B × W) 𝓘(ℝ,W) K (l x) := by
    rw [eq]
    exact h.rel.real.mdifferentiableAt
  have el : mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) l x =
      (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B) (d ∘ P.f) x).prod
        (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,W) g x) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dl.continuousAt, db.hasMFDerivAt.2.prodMk h.hg.hasMFDerivAt.2⟩
  have ed := h.inv.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp t h.hd h.he, mfderiv_id] at ed
  have ek := h.transition.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,W))
  change mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,W) g' x = mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,W) (K ∘ l) x at ek
  rw [mfderiv_comp x dK dl, mfderiv_eq_fderiv, eq, el, mfderiv_comp x hd df] at ek
  have hb : mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) d (P.f x)
      (bundleD (B := B) (V := V) P.f x a) = b := by
    rw [ha, h.point]
    exact DFunLike.congr_fun ed b
  change mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,W) g' x a = _
  rw [ek]
  exact congrArg (fun r => fderiv ℝ K (t,z₀) (r,fiberComponentD B V g x a)) hb

variable [IsScalarTower ℝ ℂ W]

theorem FiberChange.read (h : FiberChange P d e g g' K t z₀ x)
    (a : ComplexTangent B V x) (p : Bool) (b : B)
    (ha : cMap (bundleD (B := B) (V := V) P.f x) a =
      if p then incl10 (baseD e t b) else incl01 (baseD e t b)) :
    readCoord (fiberComponentD B V g' x) a =
      basePart K p b t z₀ + verticalD K (t,z₀) (readCoord (fiberComponentD B V g x) a) := by
  have hr : bundleD (B := B) (V := V) P.f x (vr a) = baseD e t b := by
    cases p <;> exact congrArg vr ha
  have hi : bundleD (B := B) (V := V) P.f x (vi a) =
      baseD e t (if p then -(Complex.I • b) else Complex.I • b) := by
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, h.complex]
      exact congrArg vi ha
    · simp only [↓reduceIte, map_neg, h.complex]
      exact congrArg vi ha
  have expand (r : B) (w : W) : fderiv ℝ K (t,z₀) (r,w) =
      fderiv ℝ K (t,z₀) (r,0) + verticalD K (t,z₀) w := by
    rw [← vertical_eq h.rel, ← map_add]
    simp
  rw [readCoord, h.differential _ _ hr, h.differential _ _ hi, expand b _, expand _ (fiberComponentD B V g x (vi a))]
  have en (r : B) : fderiv ℝ K (t,z₀) (-r,0) = -fderiv ℝ K (t,z₀) (r,0) := by
    rw [← map_neg]
    simp
  cases p <;> simp [readCoord, basePart, splitC, NzLean.ComplexGeometry.AssociatedBundle.coeff10,
    NzLean.ComplexGeometry.AssociatedBundle.coeff01, en, smul_add, smul_sub] <;> abel

theorem representative_projection (p : Bool) (b : B) :
    cMap (bundleD (B := B) (V := V) P.f x) (representative P A D p x b) =
      if p then incl10 b else incl01 b := by
  rw [← quotientToComplexBase_mk]
  cases p
  · have eq : (P.T01 x).mkQ (representative P A D false x b) =
        dbarLift P D x ⟨incl01 b,b,rfl⟩ := Classical.choose_spec ((P.T01 x).mkQ_surjective _)
    rw [eq, dbarLift_right]
    rfl
  · have eq : (P.T01 x).mkQ (representative P A D true x b) =
        A.sectionMap x b := Classical.choose_spec ((P.T01 x).mkQ_surjective _)
    rw [eq]
    exact A.rightInverse x b

variable {k k' : B × W → X} {τ : B → B}

theorem FiberChange.related
    (h : ∀ᶠ z in 𝓝 z₀, FiberChange P d e g g' K t z (k (t,z)) ∧
      k' (τ t,K (t,z)) = k (t,z))
    (p : Bool) (b : B)
    (hb : baseD e' (τ t) (fderiv ℂ τ t b) = baseD e t b) :
    Related K (coefficient P A D p e g k b)
      (coefficient P A D p e' g' k' (fderiv ℂ τ t b)) p b t (τ t) z₀ := by
  unfold Related
  filter_upwards [h] with z hz
  dsimp only [coefficient]
  rw [hz.2, hb]
  exact hz.1.read _ p b (representative_projection A D p _)

/-- Vertical frame transformation as a consequence of the tangent map. -/
theorem FiberChange.vertical (h : FiberChange P d e g g' K t z₀ x) (a : P.T10 x) :
    readCoord (fiberComponentD B V g' x) a.val =
      verticalD K (t,z₀) (readCoord (fiberComponentD B V g x) a.val) := by
  have ha : cMap (bundleD (B := B) (V := V) P.f x) a.val = 0 := includeVertical_zero P x a
  have r := h.read a.val true 0 (by rw [ha, map_zero]; simp [incl10]; rfl)
  have ez : ((0 : B),(0 : W)) = (0 : B × W) := rfl
  simpa [ez, basePart, splitC, NzLean.ComplexGeometry.AssociatedBundle.coeff10] using r

/-- Simultaneous change of base and fiber coordinates on a neighborhood
of a given section value. Only the ordinary fiber Christoffel coefficients
are compared, before forming the pullback connection. -/
structure Change (P : ComplexFiberBundleOver B V X S Y)
    (u : SmoothSection B V P.f) (d : S → B) (e e' : B → S)
    (g g' : X → W) (k k' : B × W → X) (τ : B → B) (K : B × W → W)
    (C C' : B × W → W →L[ℂ] W →L[ℂ] W) (t : B) : Prop where
  hol : ContDiffAt ℂ 2 τ t
  base : e' ∘ τ =ᶠ[𝓝 t] e
  smooth : ContDiffAt ℝ 2 K (t,graphValue P u e g t)
  change : ∀ᶠ y in 𝓝 (t,graphValue P u e g t),
    FiberChange P d e g g' K y.1 y.2 (k y) ∧ k' (τ y.1,K y) = k y
  symbols : Christoffel K C C' t (τ t) (graphValue P u e g t)

variable (P) (ι : Type*)

/-- An adapted cover along u. The regularity tests on contracted lifts
are the same as in the chart computation. All frame entries are tied to
the original coordinate differentials. -/
structure Charts (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] where
  dom : ι → Set S
  cover : ∀ s, ∃ i, s ∈ dom i
  coord : ι → S → B
  e : ι → B → S
  g : ι → X → W
  k : ι → B × W → X
  C : ι → B × W → W →L[ℂ] W →L[ℂ] W
  inverse : ∀ i s, s ∈ dom i → e i (coord i s) = s
  near : ∀ i s, s ∈ dom i → ∀ᶠ y in 𝓝 (coord i s),
    e i y ∈ dom i ∧ coord i (e i y) = y
  adapted : ∀ i s, s ∈ dom i → AdaptedAt P u (e i) (g i) (k i) (coord i s)
  graph : ∀ i s, s ∈ dom i → ContDiffAt ℝ 2 (graphValue P u (e i) (g i)) (coord i s)
  rel : ∀ i s, s ∈ dom i → ∀ p b, RelativeAt (coefficient P A D p (e i) (g i) (k i) b)
    (coord i s,graphValue P u (e i) (g i) (coord i s))
  torsion : ∀ i s, s ∈ dom i → ∀ a b,
    C i (coord i s,graphValue P u (e i) (g i) (coord i s)) a b =
    C i (coord i s,graphValue P u (e i) (g i) (coord i s)) b a
  frame : ∀ i s, s ∈ dom i → P.T10 (u.map s) ≃ₗ[ℂ] W
  frame_eq : ∀ i s (hi : s ∈ dom i) a,
    frame i s hi a = readCoord (fiberComponentD B V (g i) (u.map s)) a.val
  baseFrame : ∀ i s, s ∈ dom i → B ≃ₗ[ℂ] B
  base_eq : ∀ i s (hi : s ∈ dom i) b, baseD (e i) (coord i s) (baseFrame i s hi b) = b
  overlap : ∀ i j s, s ∈ dom i → s ∈ dom j → ∃ τ K,
    τ (coord i s) = coord j s ∧ Change P u (coord i) (e i) (e j) (g i) (g j)
      (k i) (k j) τ K (C i) (C j) (coord i s)

namespace Charts

variable {P u A D ι} (F : Charts P u A D ι W)
  {i j : ι} {s : S}

abbrev U (i : ι) := graphValue P u (F.e i) (F.g i)
abbrev lift (i : ι) (p : Bool) (b : B) := coefficient P A D p (F.e i) (F.g i) (F.k i) b
abbrev form (i : ι) (p : Bool) (b : B) := intrinsic P u A D p (F.e i) (F.g i) b

omit [IsScalarTower ℝ ℂ W] in
theorem adapted_near (hi : s ∈ F.dom i) :
    ∀ᶠ y in 𝓝 (F.coord i s), AdaptedAt P u (F.e i) (F.g i) (F.k i) y := by
  filter_upwards [F.near i s hi] with y hy
  exact hy.2 ▸ F.adapted i (F.e i y) hy.1

omit [IsScalarTower ℝ ℂ W] in
theorem form_local (hi : s ∈ F.dom i) (p : Bool) (b : B) :
    F.form i p b =ᶠ[𝓝 (F.coord i s)] defect p (F.lift i p b) (F.U i) b :=
  (F.adapted_near hi).mono fun _ h => intrinsic_eq_defect P u A D h p b

theorem form_diff (hi : s ∈ F.dom i) (p : Bool) (b : B) :
    DifferentiableAt ℝ (F.form i p b) (F.coord i s) :=
  (smooth_defect (F.graph i s hi) (F.rel i s hi p b).real p b).congr_of_eventuallyEq
    (F.form_local hi p b)



/-- The real-linear map in the last slot of an intrinsic section
derivative. Only values on the chart domain will be used. -/
def matrix (i : ι) (p : Bool) (y : B) : B →L[ℝ] W := by
  classical
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  by_cases h : F.e i y ∈ F.dom i
  · let r := F.e i y
    let L := F.frame i r h
    let J := baseD (F.e i) y
    exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := fun b => if p then L (partialOp P u A r (J b))
        else L (dbar P u D r (baseBar (J b)))
      map_add' := by intro b c; cases p <;> simp
      map_smul' := by
        intro a b
        rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ a (J b)]
        have ea : algebraMap ℝ ℂ a = (a : ℂ) := rfl
        cases p <;> simp only [map_smul, map_smulₛₗ, ↓reduceIte, Bool.false_eq_true,
          RingHom.id_apply, ea, Complex.conj_ofReal]
        all_goals exact IsScalarTower.algebraMap_smul ℂ a _ }
  · exact 0

theorem matrix_eq (hy : F.e i t ∈ F.dom i) (p : Bool) (b : B) :
    F.matrix i p t b = F.form i p b t := by
  classical
  unfold matrix
  rw [dite_eq_left hy]
  cases p
  · exact F.frame_eq _ _ hy _
  · exact F.frame_eq _ _ hy _

theorem matrix_near (hi : s ∈ F.dom i) (p : Bool) (b : B) :
    (fun y => F.matrix i p y b) =ᶠ[𝓝 (F.coord i s)] F.form i p b :=
  (F.near i s hi).mono fun _ hy => F.matrix_eq hy.1 p b

theorem matrix_diff (hi : s ∈ F.dom i) (p : Bool) :
    DifferentiableAt ℝ (F.matrix i p) (F.coord i s) :=
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  NonlinearHodge.PaperGeometry.differentiableAt_of_columns fun b =>
    (F.form_diff hi p b).congr_of_eventuallyEq (F.matrix_near hi p b)

theorem matrix_I (hi : s ∈ F.dom i) (p : Bool) (b : B) :
    F.matrix i p (F.coord i s) (Complex.I • b) =
      if p then Complex.I • F.matrix i p (F.coord i s) b
      else -(Complex.I • F.matrix i p (F.coord i s) b) := by
  classical
  have hy := (F.near i s hi).self_of_nhds.1
  unfold matrix
  rw [dite_eq_left hy]
  have hb := (F.adapted i s hi).complex b
  cases p <;> simp [hb]

variable (hi : s ∈ F.dom i) (hj : s ∈ F.dom j)
    (ht : τ (F.coord i s) = F.coord j s)
    (h : Change P u (F.coord i) (F.e i) (F.e j) (F.g i) (F.g j)
      (F.k i) (F.k j) τ K (F.C i) (F.C j) (F.coord i s))

include h ht hj in
omit [IsScalarTower ℝ ℂ W] in
theorem base_change :
    ∀ᶠ y in 𝓝 (F.coord i s), ∀ b, baseD (F.e j) (τ y) (fderiv ℂ τ y b) =
      baseD (F.e i) y b := by
  have ha := F.adapted_near hj
  rw [← ht] at ha
  filter_upwards [h.hol.eventually (by simp), h.hol.continuousAt.eventually ha,
    h.base.eventuallyEq_nhds] with y hy he heq
  have hτ := (hy.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp y he.base hτ.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hτ.fderiv] at hd
  exact fun b => DFunLike.congr_fun hd b

include h hi in
omit [IsScalarTower ℝ ℂ W] in
theorem graph_change :
    F.U j ∘ τ =ᶠ[𝓝 (F.coord i s)] fun y => K (y,F.U i y) := by
  have dc : ContinuousAt (fun t => (t,F.U i t)) (F.coord i s) :=
    continuousAt_id.prodMk (F.graph i s hi).continuousAt
  filter_upwards [dc.eventually h.change, h.base, F.adapted_near hi] with y hy hy' hy''
  have hg := hy.1.transition.eq_of_nhds
  change F.g j (F.k i (y,F.U i y)) =
    K (F.coord i (P.f (F.k i (y,F.U i y))), F.g i (F.k i (y,F.U i y))) at hg
  have hp : P.f (F.k i (y,F.U i y)) = F.e i y := hy.1.point
  have hf : F.g i (F.k i (y,F.U i y)) = F.U i y := hy.1.value
  have hd : F.coord i (F.e i y) = y := hy.1.inv.eq_of_nhds
  have hdec : F.k i (y,F.U i y) = u.map (F.e i y) := hy''.decode
  rw [hp, hf, hd, hdec] at hg
  change F.e j (τ y) = F.e i y at hy'
  change F.g j (u.map (F.e j (τ y))) = _
  rwa [hy']

include h hi in
omit [IsScalarTower ℝ ℂ W] in
theorem fiber_near :
    ∀ᶠ y in 𝓝 (F.coord i s), ∀ᶠ z in 𝓝 (F.U i y),
      FiberChange P (F.coord i) (F.e i) (F.g i) (F.g j) K y z (F.k i (y,z)) ∧
        F.k j (τ y,K (y,z)) = F.k i (y,z) := by
  have dc : ContinuousAt (fun t => (t,F.U i t)) (F.coord i s) :=
    continuousAt_id.prodMk (F.graph i s hi).continuousAt
  filter_upwards [dc.eventually h.change.eventually_nhds] with y hy
  have dv : ContinuousAt (fun z => (y,z)) (F.U i y) := continuousAt_const.prodMk continuousAt_id
  exact dv.eventually hy

include h hi hj ht in
theorem lift_change (p : Bool) (b : B) :
    ∀ᶠ y in 𝓝 (F.coord i s), Related K (F.lift i p b) (F.lift j p (fderiv ℂ τ y b))
      p b y (τ y) (F.U i y) := by
  filter_upwards [F.fiber_near hi h, F.base_change hj ht h] with y hf hb
  exact FiberChange.related A D hf p b (hb b)

include h hi hj ht in
theorem form_change (q : Bool) (c : B) :
    (fun y => F.matrix j q (τ y) (fderiv ℂ τ y c)) =ᶠ[𝓝 (F.coord i s)]
      fun y => fderiv ℝ K (y,F.U i y) (0,F.form i q c y) := by
  have hj₀ := F.near j s hj
  have hj₁ := F.adapted_near hj
  have hj₂ := (F.graph j s hj).eventually (by simp)
  rw [← ht] at hj₀ hj₁ hj₂
  have dc := h.hol.continuousAt
  filter_upwards [F.lift_change hi hj ht h q c, F.fiber_near hi h, F.form_local hi q c,
    h.hol.eventually (by simp), (F.graph i s hi).eventually (by simp),
    (F.graph_change hi h).eventuallyEq_nhds, dc.eventually hj₀, dc.eventually hj₁,
    dc.eventually hj₂] with y hrel hf hform dτ di he hj' ha dj
  have hK := hf.self_of_nhds.1.rel
  rw [F.matrix_eq hj'.1, form, intrinsic_eq_defect P u A D ha, hform, vertical_eq hK]
  exact defect_change hK (di.differentiableAt two_ne_zero) (dj.differentiableAt two_ne_zero)
    (dτ.differentiableAt two_ne_zero) he hrel

/-- One contraction of a covariant derivative, in constant base directions. -/
def ordered (i : ι) (p q : Bool) (b c : B) (t : B) :=
  pullbackD p (F.C i) (F.lift i p b) (F.U i) b (F.form i q c) t

def second (i : ι) (p q : Bool) (b c : B) (t : B) :=
  F.ordered i p q b c t - F.ordered i q p c b t

def curvature (i : ι) (p q : Bool) (b c : B) (t : B) :=
  chartCurvature p q (F.lift i p b) (F.lift i q c) (t,F.U i t) b c

include hi in
theorem second_eq (p q : Bool) (b c : B) :
    F.second i p q b c (F.coord i s) = -F.curvature i p q b c (F.coord i s) :=
  intrinsic_second_derivative P u A D p q b c (F.C i) (F.adapted_near hi)
    (F.graph i s hi) (F.rel i s hi p b) (F.rel i s hi q c) (F.torsion i s hi)

include h hi hj ht in
theorem ordered_change (p q : Bool) (b c : B) :
    let t := F.coord i s
    let T := fderiv ℂ τ t
    F.ordered j p q (T b) (T c) (F.coord j s) =
      verticalD K (t,F.U i t) (F.ordered i p q b c t) -
      (if p = q then F.matrix j q (F.coord j s) (fderiv ℂ (fderiv ℂ τ) t b c) else 0) := by
  let t := F.coord i s
  have hu' := (F.graph j s hj).differentiableAt two_ne_zero
  have hΔ := F.rel j s hj p (fderiv ℂ τ t b)
  have hR := F.matrix_diff hj q
  have hI := F.matrix_I hj q
  rw [← ht] at hu' hΔ hR hI
  have hc := pullback_change_slot h.smooth
    ((F.fiber_near hi h).self_of_nhds.mono fun _ hv => hv.1.rel)
    ((F.graph i s hi).differentiableAt two_ne_zero) hu' h.hol (F.graph_change hi h)
    (F.rel i s hi p b) hΔ (F.lift_change hi hj ht h p b).self_of_nhds h.symbols
    (F.form_diff hi q c) hR q c hI (F.form_change hi hj ht h q c)
  rw [ht] at hc
  rw [pullbackD_congr (F.matrix_near hj q _)] at hc
  exact hc

include h hi hj ht in
theorem second_change (p q : Bool) (b c : B) :
    let t := F.coord i s
    let T := fderiv ℂ τ t
    F.second j p q (T b) (T c) (F.coord j s) =
      verticalD K (t,F.U i t) (F.second i p q b c t) := by
  dsimp only
  rw [second, F.ordered_change hi hj ht h p q, F.ordered_change hi hj ht h q p, second,
    map_sub, (h.hol.isSymmSndFDerivAt (by simp)).eq b c]
  by_cases hp : p = q
  · subst p
    simp
  · simp [hp, Ne.symm hp]

include h hi ht hj in
omit [IsScalarTower ℝ ℂ W] in
theorem baseFrame_change (b : B) :
    fderiv ℂ τ (F.coord i s) (F.baseFrame i s hi b) = F.baseFrame j s hj b := by
  have e := (F.base_change hj ht h).self_of_nhds (F.baseFrame i s hi b)
  rw [ht, F.base_eq] at e
  obtain ⟨a,ha⟩ := (F.baseFrame j s hj).surjective
    (fderiv ℂ τ (F.coord i s) (F.baseFrame i s hi b))
  rw [← ha, F.base_eq] at e
  rw [← ha, e]

include h hi hj in
theorem frame_change (a : P.T10 (u.map s)) :
    F.frame j s hj a =
      verticalD K (F.coord i s, F.U i (F.coord i s)) (F.frame i s hi a) := by
  have hx := (F.fiber_near hi h).self_of_nhds.self_of_nhds.1
  have eq : F.k i (F.coord i s,F.U i (F.coord i s)) = u.map s :=
    (F.adapted i s hi).decode.trans (congrArg u.map (F.inverse i s hi))
  rw [eq] at hx
  rw [F.frame_eq, F.frame_eq]
  exact hx.vertical a

/-- The restriction of a section of u* T₍X/S₎ to a product chart. -/
def component (σ : ∀ s : S, P.T10 (u.map s)) (i : ι) (y : B) :=
  readCoord (fiberComponentD B V (F.g i) (u.map (F.e i y))) (σ (F.e i y)).val

def Regular (σ : ∀ s : S, P.T10 (u.map s)) : Prop :=
  ∀ i s, s ∈ F.dom i → DifferentiableAt ℝ (F.component σ i) (F.coord i s)

variable {σ : ∀ s : S, P.T10 (u.map s)}

include h hi in
theorem component_change (σ : ∀ s : S, P.T10 (u.map s)) :
    F.component σ j ∘ τ =ᶠ[𝓝 (F.coord i s)]
      fun y => fderiv ℝ K (y,F.U i y) (0,F.component σ i y) := by
  filter_upwards [F.fiber_near hi h, F.adapted_near hi, h.base] with y hf hy he
  have hx := hf.self_of_nhds.1
  have hv : F.k i (y,F.U i y) = u.map (F.e i y) := hy.decode
  rw [hv] at hx
  change F.e j (τ y) = F.e i y at he
  rw [Function.comp_apply, vertical_eq hx.rel, component, he]
  exact hx.vertical _

/-- Covariant derivative of an arbitrary vertical section, in chart i. -/
def covariant (σ : ∀ s : S, P.T10 (u.map s)) (i : ι) (p : Bool) (b t : B) :=
  pullbackD p (F.C i) (F.lift i p b) (F.U i) b (F.component σ i) t

include h hi hj ht in
theorem covariant_change (hσ : F.Regular σ) (p : Bool) (b : B) :
    F.covariant σ j p (F.baseFrame j s hj b) (F.coord j s) =
      verticalD K (F.coord i s,F.U i (F.coord i s))
        (F.covariant σ i p (F.baseFrame i s hi b) (F.coord i s)) := by
  let a := F.baseFrame i s hi b
  have hu' := (F.graph j s hj).differentiableAt two_ne_zero
  have hΔ := F.rel j s hj p (fderiv ℂ τ (F.coord i s) a)
  have hs' := hσ j s hj
  rw [← ht] at hu' hΔ hs'
  have hc := pullback_change h.smooth
    ((F.fiber_near hi h).self_of_nhds.mono fun _ hv => hv.1.rel)
    ((F.graph i s hi).differentiableAt two_ne_zero) hu' (h.hol.differentiableAt two_ne_zero)
    (F.graph_change hi h) (F.rel i s hi p a) hΔ
    (F.lift_change hi hj ht h p a).self_of_nhds h.symbols
    (hσ i s hi) hs' (F.component_change hi h σ)
  unfold a at hc
  rw [ht, F.baseFrame_change hi hj ht h] at hc
  exact hc

/-- The chart formula of Definition 2.19 defines a single directional
derivative in the actual vertical spaces along u. -/
theorem global_pullback (hσ : F.Regular σ) (p : Bool) :
    ∃! L : ∀ s : S, B → P.T10 (u.map s),
      ∀ i s (hi : s ∈ F.dom i) b, F.frame i s hi (L s b) =
        F.covariant σ i p (F.baseFrame i s hi b) (F.coord i s) := by
  let a := fun s => Classical.choose (F.cover s)
  have ha (s : S) : s ∈ F.dom (a s) := Classical.choose_spec (F.cover s)
  let L := fun s b => (F.frame (a s) s (ha s)).symm
    (F.covariant σ (a s) p (F.baseFrame (a s) s (ha s) b) (F.coord (a s) s))
  refine ⟨L, ?_, ?_⟩
  · intro j s hj b
    obtain ⟨τ,K,ht,h⟩ := F.overlap (a s) j s (ha s) hj
    rw [F.frame_change (ha s) hj h, F.covariant_change (ha s) hj ht h hσ]
    unfold L
    rw [LinearEquiv.apply_symm_apply]
  · intro M hM
    funext s b
    apply (F.frame (a s) s (ha s)).injective
    rw [hM]
    exact ((F.frame (a s) s (ha s)).apply_symm_apply _).symm

/-- For each pair of types, evaluate in the base and fiber frames at s. -/
def RepresentsSecond (p q : Bool) (L : ∀ s : S, B → B → P.T10 (u.map s)) : Prop :=
  ∀ i s (hi : s ∈ F.dom i) b c, F.frame i s hi (L s b c) =
    F.second i p q (F.baseFrame i s hi b) (F.baseFrame i s hi c) (F.coord i s)

def RepresentsCurvature (p q : Bool) (L : ∀ s : S, B → B → P.T10 (u.map s)) : Prop :=
  ∀ i s (hi : s ∈ F.dom i) b c, F.frame i s hi (L s b c) =
    F.curvature i p q (F.baseFrame i s hi b) (F.baseFrame i s hi c) (F.coord i s)

/-- Proposition 2.22 in the adapted cover. There is a unique pair of
globally defined directional families representing the exterior derivative
of the intrinsic section operators and the restriction of the curvature
in every chart. They are negatives on the actual fibers of u* T₍X/S₎.
Both pure types and the mixed sum are covered. -/
theorem global_second_derivative (p q : Bool) :
    ∃! L : (∀ s : S, B → B → P.T10 (u.map s)) × (∀ s : S, B → B → P.T10 (u.map s)),
      F.RepresentsSecond p q L.1 ∧ F.RepresentsCurvature p q L.2 ∧ L.1 = -L.2 := by
  let a := fun s => Classical.choose (F.cover s)
  have ha (s : S) : s ∈ F.dom (a s) := Classical.choose_spec (F.cover s)
  let L := fun s b c => (F.frame (a s) s (ha s)).symm
    (F.second (a s) p q (F.baseFrame (a s) s (ha s) b)
      (F.baseFrame (a s) s (ha s) c) (F.coord (a s) s))
  have hL : F.RepresentsSecond p q L := by
    intro j s hj b c
    obtain ⟨τ,K,ht,h⟩ := F.overlap (a s) j s (ha s) hj
    have e := F.second_change (ha s) hj ht h p q
      (F.baseFrame (a s) s (ha s) b) (F.baseFrame (a s) s (ha s) c)
    dsimp only at e
    rw [F.baseFrame_change (ha s) hj ht h, F.baseFrame_change (ha s) hj ht h] at e
    rw [F.frame_change (ha s) hj h, e]
    unfold L
    rw [LinearEquiv.apply_symm_apply]
  have hR : F.RepresentsCurvature p q (-L) := by
    intro i s hi b c
    change F.frame i s hi (-(L s b c)) = _
    rw [map_neg, hL i s hi, F.second_eq hi, neg_neg]
  refine ⟨(L,-L), ⟨hL,hR,(neg_neg L).symm⟩, ?_⟩
  rintro ⟨M,R⟩ ⟨hM,hR',_⟩
  apply Prod.ext
  · funext s b c
    apply (F.frame (a s) s (ha s)).injective
    exact (hM _ _ (ha s) b c).trans (hL _ _ (ha s) b c).symm
  · funext s b c
    apply (F.frame (a s) s (ha s)).injective
    exact (hR' _ _ (ha s) b c).trans (hR _ _ (ha s) b c).symm

end Charts

end NonlinearBKNMorphism.Linearization.Curved
