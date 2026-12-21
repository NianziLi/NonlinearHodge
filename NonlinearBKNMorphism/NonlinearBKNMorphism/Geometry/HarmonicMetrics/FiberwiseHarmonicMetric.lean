import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SimpsonAdmissibility
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.PseudoCurvature
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, Introduction, Definition 1.13.

The parent definition calls a modeled fiberwise Kähler metric harmonic
when the pseudo-curvature of its Simpson pair vanishes. We construct the
pair from the unique glued coefficient on the domain established in
`locallyDefined_iff`. The three components are vertical tangent vectors.
Their vanishing is equivalent to testing every local representative in
its unitary frame.

Existence in Proposition 1.14 and the construction and comparison of the
moduli spaces for Theorem 1.16 remain separate geometric problems.
-/

noncomputable section

set_option maxHeartbeats 2700000

open scoped Manifold ContDiff Topology
open Filter
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

universe u

variable {S X Y : ComplexManifold.{u}}
variable {D : FlatBundle S X Y} {m : ModelForm Y} {g : FiberForm D}

/-- The almost Higgs field is half the difference of the flat and Chern
almost connections. -/
def theta (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) : X.model :=
  (1 / 2 : ℂ) • (F.horizontal x v - chernLift F b x v)

/-- The conjugation convention of the paper is minus the involution
fixing the real symmetry space. -/
def conjugateTheta (b : Coefficient S X) (x : X.carrier) (v : S.model) : X.model :=
  -((1 / 2 : ℂ) • (b x (Complex.I • v) - Complex.I • b x v))

def dolbeaultCorrection (b : Coefficient S X) (x : X.carrier) (v : S.model) : X.model :=
  -conjugateTheta b x v

/-- The first entry encodes the original antiholomorphic lift by its
conjugate. The second is the vertical correction to the Dolbeault operator. -/
def dolbeaultLift (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) : X.model × X.model :=
  (F.horizontal x v, dolbeaultCorrection b x v)

theorem theta_I (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    theta F b x (Complex.I • v) = Complex.I • theta F b x v := by
  unfold theta
  rw [same_dolbeault, smul_comm (1 / 2 : ℂ) Complex.I]

theorem conjugateTheta_I (b : Coefficient S X) (x : X.carrier) (v : S.model) :
    conjugateTheta b x (Complex.I • v) = -(Complex.I • conjugateTheta b x v) := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  have he : b x (Complex.I • (Complex.I • v)) - Complex.I • b x (Complex.I • v) =
      -(Complex.I • (b x (Complex.I • v) - Complex.I • b x v)) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_sub,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  unfold conjugateTheta
  rw [he, smul_neg, neg_neg, smul_neg, neg_neg, smul_comm (1 / 2 : ℂ) Complex.I]

/-- The two real fields in the conjugation formula belong to the same
transported real form on the entire fiber. -/
theorem theta_parts (a : UnitaryAtlas D m g) {b : Coefficient S X}
    (hb : projects a b) {t : Frame S X Y D.proj} (ht : t ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (v : S.model) :
    ∃ R J : Fiber D s → X.model,
      R ∈ transported D a.basis t s ∧ J ∈ transported D a.basis t s ∧
      (fun x : Fiber D s => theta D b x.val v) =
        (1 / 2 : ℂ) • (R + Complex.I • J) ∧
      (fun x : Fiber D s => conjugateTheta b x.val v) =
        -((1 / 2 : ℂ) • (R - Complex.I • J)) := by
  refine ⟨fiberValue D b s (Complex.I • v), fiberValue D b s v,
    (hb t ht).1.1 s hs (Complex.I • v), (hb t ht).1.1 s hs v, ?_, ?_⟩
  · funext x
    exact congrArg (fun z : X.model => (1 / 2 : ℂ) • z)
      (lift_difference D b x.val v)
  · rfl

theorem pair_vertical (a : UnitaryAtlas D m g) {b : Coefficient S X}
    (hb : projects a b) (x : X.carrier) (v : S.model) :
    dProj D x (theta D b x v) = 0 ∧ dProj D x (dolbeaultLift D b x v).2 = 0 := by
  have hv := projects_vertical a hb x v
  have hi := projects_vertical a hb x (Complex.I • v)
  constructor
  · unfold theta
    rw [lift_difference, (dProj D x).map_smul, map_add, (dProj D x).map_smul,
      hi, hv, smul_zero, add_zero, smul_zero]
  · change dProj D x (-(-((1 / 2 : ℂ) •
      (b x (Complex.I • v) - Complex.I • b x v)))) = 0
    rw [neg_neg, (dProj D x).map_smul, map_sub, (dProj D x).map_smul,
      hi, hv, smul_zero, sub_zero, smul_zero]

/-- Real directional derivative of the components in a fixed chart. -/
def realDerivative (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) : P.model :=
  letI : NormedSpace ℝ P.model := realModel P
  fderiv ℝ (inChart P Z x) (chartAt P.model x x) v

/-- The project Dolbeault derivative with its antilinear normalization. -/
def barDerivative (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) : P.model :=
  letI : NormedSpace ℝ P.model := realModel P
  letI : IsScalarTower ℝ ℂ P.model := realTower P
  LocalDolbeault.dbar (inChart P Z x) (chartAt P.model x x) v

theorem barDerivative_formula (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) :
    barDerivative P Z x v = (2 : ℂ)⁻¹ •
      (realDerivative P Z x v + Complex.I • realDerivative P Z x (Complex.I • v)) := rfl

theorem barDerivative_I (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) :
    barDerivative P Z x (Complex.I • v) = -(Complex.I • barDerivative P Z x v) := by
  letI : NormedSpace ℝ P.model := realModel P
  letI : IsScalarTower ℝ ℂ P.model := realTower P
  exact LocalDolbeault.antiPart_apply_I
    (fderiv ℝ (inChart P Z x) (chartAt P.model x x)) v

/-- The complementary complex-linear Wirtinger derivative. -/
def holDerivative (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) : P.model :=
  (2 : ℂ)⁻¹ • (realDerivative P Z x v -
    Complex.I • realDerivative P Z x (Complex.I • v))

theorem derivative_split (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (x : P.carrier) (v : P.model) :
    holDerivative P Z x v + barDerivative P Z x v = realDerivative P Z x v := by
  have h (z w : P.model) : z - w + (z + w) = (2 : ℂ) • z := by
    rw [two_smul ℂ]
    abel
  rw [holDerivative, barDerivative_formula, ← smul_add, h, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- The complex Lie bracket uses the (1,0) derivatives of the two fields. -/
def verticalBracket (P : ComplexManifold.{u})
    (U W : P.carrier → P.model) (x : P.carrier) : P.model :=
  holDerivative P W x (U x) - holDerivative P U x (W x)

/-- For fiber-holomorphic fields the vertical antiholomorphic derivatives
vanish, recovering the formula using their real differentials. -/
theorem bracket_eq_real (P : ComplexManifold.{u}) (U W : P.carrier → P.model)
    (x : P.carrier) (hU : barDerivative P U x (W x) = 0)
    (hW : barDerivative P W x (U x) = 0) :
    verticalBracket P U W x =
      realDerivative P W x (U x) - realDerivative P U x (W x) := by
  have hu := derivative_split P U x (W x)
  have hw := derivative_split P W x (U x)
  rw [hU, add_zero] at hu
  rw [hW, add_zero] at hw
  rw [verticalBracket, hw, hu]

/-- Projection to the kernel of the actual tangent map along the flat
horizontal splitting. -/
def verticalPart (F : FlatBundle S X Y) (x : X.carrier) (w : X.model) :
    Vertical F x :=
  ⟨w - F.horizontal x (dProj F x w), by
    change dProj F x (w - F.horizontal x (dProj F x w)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (F.splitting x (dProj F x w)).symm⟩

theorem verticalPart_of_vertical (F : FlatBundle S X Y) (x : X.carrier)
    (w : Vertical F x) : verticalPart F x w.val = w := by
  apply Subtype.ext
  change w.val - F.horizontal x (dProj F x w.val) = w.val
  have h : dProj F x w.val = 0 := w.property
  rw [h, map_zero, sub_zero]

def contracted (F : FlatBundle S X Y) (Z : X.carrier → S.model → X.model)
    (x : X.carrier) (v : S.model) : X.carrier → X.model :=
  fun p => Z p (extendDirection S (F.proj x) v (F.proj p))

abbrev CurvatureValues (F : FlatBundle S X Y) :=
  (x : X.carrier) → S.model → S.model →
    Vertical F x × Vertical F x × Vertical F x

/-- The three contractions of G in order (2,0), (1,1), (0,2).
The mixed and (0,2) signs are those of PaperGeometry.PseudoCurvature.
The original Dolbeault derivative is taken along the conjugate of the
flat horizontal lift. The remaining brackets differentiate the actual
vertical fields after extending the base vectors in fixed coordinates. -/
def curvatureTensor (F : FlatBundle S X Y) (b : Coefficient S X) :
    CurvatureValues F :=
  fun x u v =>
    let U := contracted F (theta F b) x u
    let W := contracted F (theta F b) x v
    let A := contracted F (dolbeaultCorrection b) x u
    let C := contracted F (dolbeaultCorrection b) x v
    (verticalPart F x (verticalBracket X U W x),
      verticalPart F x (-barDerivative X U x (F.horizontal x v) + verticalBracket X U C x),
      verticalPart F x (barDerivative X C x (F.horizontal x u) -
        barDerivative X A x (F.horizontal x v) + verticalBracket X A C x))

/-- Differentiation in a chart depends only on the germ of the field. -/
theorem realDerivative_congr (P : ComplexManifold.{u})
    {U V : P.carrier → P.model} {x : P.carrier}
    (h : U =ᶠ[𝓝 x] V) (v : P.model) :
    realDerivative P U x v = realDerivative P V x v := by
  letI : NormedSpace ℝ P.model := realModel P
  let e := chartAt P.model x
  have hx : x ∈ e.source := mem_chart_source P.model x
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hlim := (e.symm.continuousAt (e.map_source hx)).tendsto
    rw [e.left_inv hx] at hlim
    exact hlim
  have hs : ∀ᶠ z in 𝓝 (e x), U (e.symm z) = V (e.symm z) := he.eventually h
  have hc : inChart P U x =ᶠ[𝓝 (e x)] inChart P V x := by
    filter_upwards [hs] with z hz
    exact congrArg (fun w : P.model =>
      mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,P.model) e (e.symm z) w) hz
  have hL : fderiv ℝ (inChart P U x) (e x) = fderiv ℝ (inChart P V x) (e x) :=
    hc.fderiv_eq
  exact congrArg (fun L : P.model →L[ℝ] P.model => L v) hL

theorem barDerivative_congr (P : ComplexManifold.{u})
    {U V : P.carrier → P.model} {x : P.carrier}
    (h : U =ᶠ[𝓝 x] V) (v : P.model) :
    barDerivative P U x v = barDerivative P V x v := by
  rw [barDerivative_formula P U, barDerivative_formula P V,
    realDerivative_congr P h v, realDerivative_congr P h (Complex.I • v)]

theorem verticalBracket_congr (P : ComplexManifold.{u})
    {U W U' W' : P.carrier → P.model} {x : P.carrier}
    (hu : U =ᶠ[𝓝 x] U') (hw : W =ᶠ[𝓝 x] W') :
    verticalBracket P U W x = verticalBracket P U' W' x := by
  unfold verticalBracket holDerivative
  rw [hu.eq_of_nhds, hw.eq_of_nhds,
    realDerivative_congr P hw (U' x), realDerivative_congr P hw (Complex.I • U' x),
    realDerivative_congr P hu (W' x), realDerivative_congr P hu (Complex.I • W' x)]

/-- A change of representative outside a neighborhood has no effect on
any of the three curvature contractions at the point. -/
theorem curvatureTensor_congr (F : FlatBundle S X Y) {b c : Coefficient S X}
    {x : X.carrier} (h : b =ᶠ[𝓝 x] c) (u v : S.model) :
    curvatureTensor F b x u v = curvatureTensor F c x u v := by
  have hθ (w : S.model) : contracted F (theta F b) x w =ᶠ[𝓝 x]
      contracted F (theta F c) x w := by
    filter_upwards [h] with p hp
    simp only [contracted, theta, lift_difference, hp]
  have hA (w : S.model) : contracted F (dolbeaultCorrection b) x w =ᶠ[𝓝 x]
      contracted F (dolbeaultCorrection c) x w := by
    filter_upwards [h] with p hp
    simp only [contracted, dolbeaultCorrection, conjugateTheta, hp]
  dsimp only [curvatureTensor]
  rw [verticalBracket_congr X (hθ u) (hθ v),
    barDerivative_congr X (hθ u) (F.horizontal x v),
    verticalBracket_congr X (hθ u) (hA v),
    barDerivative_congr X (hA v) (F.horizontal x u),
    barDerivative_congr X (hA u) (F.horizontal x v),
    verticalBracket_congr X (hA u) (hA v)]

/-- The pseudo-curvature is defined on precisely the domain of the Chern
and adapted-conjugation construction. It is a global family of vertical
contractions with no failure value. -/
def resultingPseudoCurvature (a : UnitaryAtlas D m g) (h : Applicable a) :
    CurvatureValues D :=
  curvatureTensor D (simpsonCoefficient a h)

theorem curvature_spec (a : UnitaryAtlas D m g) (h : Applicable a)
    (G : CurvatureValues D) :
    resultingPseudoCurvature a h = G ↔
      ∃ b : Coefficient S X, projects a b ∧ curvatureTensor D b = G := by
  constructor
  · intro he
    exact ⟨simpsonCoefficient a h, simpsonCoefficient_projects a h, he⟩
  · rintro ⟨b, hb, he⟩
    exact (congrArg (curvatureTensor D)
      (projection_unique a (simpsonCoefficient_projects a h) hb)).trans he

/-- Li–Sheng, Introduction, `def:holomorphic_Higgs_field` (L297),
defines a flat holomorphic bundle as a holomorphic fibration equipped
with an integrable holomorphic connection. The paragraph preceding
`TangentSeqFibration_eq` (L247) defines a holomorphic fibration as a
holomorphic submersion. The horizontal splitting gives the required
surjectivity of its complex differential at every point. -/
theorem FlatBundle.holomorphicSubmersion (F : FlatBundle S X Y) :
    MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) F.proj ∧
    ∀ x : X.carrier, Function.Surjective (dProj F x) := by
  refine ⟨F.holomorphic, ?_⟩
  intro x v
  exact ⟨F.horizontal x v, F.splitting x v⟩

/-- Li–Sheng, Definition 1.13 (L343), with flat holomorphic bundle
understood as in L297. The transverse foliation characterization of
integrability following the curvature formula (L256) is expressed by
`FlatBundle.localProducts`. Its holomorphic charts are neighborhoods
of individual points of X, with horizontal plaques given by constant
fiber coordinate. The modeled metric separately supplies smooth
whole-fiber trivializations with biholomorphic fiber identifications
(L398, L1510). Holomorphic triviality over base opens (L407) and
completeness of the connection (L299) are separate conditions.

Fix the compatible unitary atlas of Definition 4.11 (L1585).
The real symmetry space consists of holomorphic
fields with Killing real part as defined after L1560. Applicability
supplies the Chern lift and adaptedness to the same smooth real bundle
(L1870, L1891, L1909). Harmonicity is vanishing of the resulting
pseudo-curvature in all three bidegrees. -/
def isHarmonic (F : FlatBundle S X Y) (model : ModelForm Y)
    (metric : FiberForm F) (atlas : UnitaryAtlas F model metric)
    (valid : Applicable atlas) : Prop :=
  resultingPseudoCurvature atlas valid = 0

/-- The global definition is equivalent to computing each component from
any local projection in each frame. Applicability supplies a local
representative everywhere, and the germ argument identifies its curvature
with that of the glued coefficient. -/
theorem isHarmonic_iff_chartwise (a : UnitaryAtlas D m g) (valid : Applicable a) :
    isHarmonic D m g a valid ↔
      ∀ t ∈ a.frames, ∀ b : Coefficient S X, inUnitaryChart a t b →
        ∀ x : X.carrier, D.proj x ∈ t.base → ∀ u v : S.model,
          frameCoordinates D t x (curvatureTensor D b x u v).1 = 0 ∧
          frameCoordinates D t x (curvatureTensor D b x u v).2.1 = 0 ∧
          frameCoordinates D t x (curvatureTensor D b x u v).2.2 = 0 := by
  let b₀ := simpsonCoefficient a valid
  have h₀ : projects a b₀ := simpsonCoefficient_projects a valid
  change curvatureTensor D b₀ = 0 ↔ _
  constructor
  · intro hz t ht b hb x hx u v
    have hlocal := local_agreement a ht hb (h₀ t ht) hx
    have he : curvatureTensor D b x u v = 0 :=
      (curvatureTensor_congr D hlocal u v).trans
        (congrFun (congrFun (congrFun hz x) u) v)
    have hzero : frameCoordinates D t x 0 = 0 :=
      (frameCoordinates_eq_zero D t x hx 0).mpr rfl
    rw [he]
    exact ⟨hzero, hzero, hzero⟩
  · intro hz
    funext x u v
    obtain ⟨t, ht, hx⟩ := a.cover (D.proj x)
    obtain ⟨h20, h11, h02⟩ := hz t ht b₀ (h₀ t ht) x hx u v
    apply Prod.ext
    · exact (frameCoordinates_eq_zero D t x hx _).mp h20
    · apply Prod.ext
      · exact (frameCoordinates_eq_zero D t x hx _).mp h11
      · exact (frameCoordinates_eq_zero D t x hx _).mp h02

end ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

end
