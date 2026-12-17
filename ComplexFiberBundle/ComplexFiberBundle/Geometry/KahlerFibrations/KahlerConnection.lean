import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerConnectionTorsor

noncomputable section

open Filter
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.AffineRH218
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.KahlerParallel
open NzLean.RelativelyKahlerFibrations.KahlerAffine49
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.KahlerFibrations

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe v

/- Li–Sheng, arXiv:2602.13838v3, Definition 4.5 (def:Kah_conn).
   We use the adapted charts of Bundle214 and the relative tangent metric
   of KahlerAffine49. The two equivalences are infinitesimal, so they do
   not require completeness of parallel transport. The construction from
   unitary charts and the converse in the parent Proposition 4.10 remain
   separate geometric problems. -/

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The real derivative of a fiber coefficient preserves the standard
complex structure precisely when the coefficient is complex differentiable. -/
private lemma complexDerivative_iff {F : V → V} {z : V}
    (hr : DifferentiableAt ℝ F z) :
    (∀ u : V, fderiv ℝ F z (Complex.I • u) =
      Complex.I • fderiv ℝ F z u) ↔ DifferentiableAt ℂ F z := by
  constructor
  · intro hI
    let L := fderiv ℝ F z
    have hi (u : V) : L (Complex.I • u) = Complex.I • L u := hI u
    have castAction (r : ℝ) (u : V) : (r : ℂ) • u = r • u := by
      change (algebraMap ℝ ℂ r) • u = _
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    have expandScalar (a : ℂ) (u : V) :
        a • u = a.re • u + a.im • (Complex.I • u) := by
      calc
        a • u = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • u := by
          rw [Complex.re_add_im]
        _ = _ := by rw [add_smul, mul_smul, castAction, castAction]
    have linear (a : ℂ) (u : V) : L (a • u) = a • L u := by
      rw [expandScalar a u, expandScalar a (L u), map_add,
        map_smul, map_smul, hi u]
    let D : V →L[ℂ] V :=
      { toFun := fun u => L u
        map_add' := fun u w => L.map_add u w
        map_smul' := fun a u => linear a u
        cont := L.continuous }
    have hsmall := hasFDerivAt_iff_isLittleO_nhds_zero.mp hr.hasFDerivAt
    refine ⟨D, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact hsmall
  · intro h u
    rw [h.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ F z).map_smul Complex.I u

/-- In the real-pair complexification, the two unbarred coordinate
readings add up to the real lift. Rotation of the input recovers the
reading of the conjugate lift. -/
private lemma readBlocks {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (z : CVec E) :
    L (vr z) = readCoord L z + readCoord L (barV z) ∧
    readCoord L (barV z) = (2 : ℂ)⁻¹ •
      (L (vr z) + Complex.I • L (vr (Complex.I • z))) := by
  have sumPair (u w : E) :
      L u = readCoord L (vec u w) + readCoord L (barV (vec u w)) := by
    change L u = (2 : ℂ)⁻¹ • (L u + Complex.I • L w) +
      (2 : ℂ)⁻¹ • (L u + Complex.I • L (-w))
    rw [map_neg, smul_neg, ← smul_add]
    have e : L u + Complex.I • L w + (L u + -(Complex.I • L w)) =
        (2 : ℂ) • L u := by
      rw [two_smul]
      abel
    rw [e, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have rot (u w : E) : Complex.I • vec u w = vec (-w) u := by
    rw [(complexificationRules L u w Complex.I (0 : V)).2.1]
    simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul,
      zero_sub, zero_add, add_zero]
  rw [(complexificationRules L 0 0 Complex.I (0 : V)).1 z]
  constructor
  · exact sumPair _ _
  · rw [rot] <;> rfl

/-- Relative Lie derivative of the fundamental form on constant
vertical coordinate fields. The horizontal field has value `(b,F p.2)`
and vertical derivative `fderiv ℝ F p.2`. Here ω(u,v) = g(Iu,v). -/
def relativeFormRate (g : B × V → MetricTensor V) (p : B × V)
    (b : B) (F : V → V) (u w : V) : ℝ :=
  fderiv ℝ g p (b,F p.2) (Complex.I • u) w +
    g p (Complex.I • fderiv ℝ F p.2 u) w +
    g p (Complex.I • u) (fderiv ℝ F p.2 w)

private lemma metricSeparates {g : B × V → MetricTensor V}
    {U : Set (B × V)} {p : B × V} {u : V}
    (hk : KahlerOn g U) (hp : p ∈ U)
    (hz : ∀ w : V, g p u w = 0) : u = 0 := by
  by_contra hn
  exact (ne_of_gt (hk.positive p hp u hn)) (hz u)

/-- Subtracting the two Lie derivative equations gives the pairing of
`D F ∘ I - I ∘ D F` with every vertical vector. -/
private lemma commutes_of_rates {g : B × V → MetricTensor V}
    {U : Set (B × V)} {p : B × V} {b : B} {F : V → V}
    (hk : KahlerOn g U) (hp : p ∈ U)
    (ho : ∀ u w : V, relativeFormRate g p b F u w = 0)
    (hm : ∀ u w : V,
      metricRate g p b (F p.2) (fderiv ℝ F p.2) u w = 0) :
    ∀ u : V, fderiv ℝ F p.2 (Complex.I • u) =
      Complex.I • fderiv ℝ F p.2 u := by
  intro u
  apply sub_eq_zero.mp
  apply metricSeparates hk hp
  intro w
  have h := (hm (Complex.I • u) w).trans (ho u w).symm
  unfold metricRate relativeFormRate at h
  rw [map_sub]
  change g p (fderiv ℝ F p.2 (Complex.I • u)) w -
    g p (Complex.I • fderiv ℝ F p.2 u) w = 0
  exact sub_eq_zero.mpr (add_left_cancel (add_right_cancel h))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]

/-- The prescribed smooth Dolbeault quotient splitting. -/
abbrev BundleDolbeault := {d : DbarField G // IsDbar G d}

/-- Purity identifies the quotient of the conjugate (1,0)-lift with
the prescribed Dolbeault operator. -/
def PureFor (d : BundleDolbeault G) (A : Lift10 G) : Prop :=
  IsLift10 G A ∧ ∀ (x : X) (b : B),
    (vertical01 G x).mkQ (barV (A x b)) = d.val x b

/-- The antiholomorphic inclusion used by IsDbar has the positive
imaginary component and is exactly the conjugate of the (1,0) inclusion. -/
theorem baseInclusion01 (b : B) :
    incl01 b = vec b (Complex.I • b) ∧
    vec b (Complex.I • b) = barV (incl10 b) := by
  refine ⟨rfl, ?_⟩
  change vec b (Complex.I • b) = vec b (-(-(Complex.I • b)))
  rw [neg_neg]

/-- For a pure lift its conjugate is a representative satisfying both
projection equations of the prescribed Dolbeault splitting. -/
theorem PureFor.conjugateRepresentative {d : BundleDolbeault G} {A : Lift10 G}
    (h : PureFor G d A) (x : X) (b : B) :
    cMap (proj G x) (barV (A x b)) = incl01 b ∧
    (vertical01 G x).mkQ (barV (A x b)) = d.val x b := by
  refine ⟨?_, h.2 x b⟩
  rw [cMap_barV (proj G x) (A x b), h.1.1 x b]
  obtain ⟨hv,hc⟩ := baseInclusion01 b
  exact (hv.trans hc).symm

/-- Coefficients of the quotient operator, independent of its representative. -/
def DbarCoefficient (d : BundleDolbeault G) (c : Coord G)
    (r : (B × V) × B → V) : Prop :=
  ∀ (x : X) (hx : x ∈ c.total.source) (u : B) (z : CVec (RealT B V x)),
    (vertical01 G x).mkQ z = d.val x ((baseFrame G c x hx).symm u) →
    readCoord (fiberD c.total x) z = r (c.total x,u)

/-- The lifting condition on the conjugate-linear quotient splitting is
fiberwise holomorphic dependence of its unbarred vertical coefficients. -/
def DbarLifting (d : BundleDolbeault G) : Prop :=
  ∀ c : Coord G, ∃ r : (B × V) × B → V,
    ContDiffOn ℝ ∞ r (c.total.target ×ˢ Set.univ) ∧
    FiberHolomorphic c.total.target r ∧ DbarCoefficient G d c r

/-- Vertical coefficient of the real horizontal lift in an adapted chart.
The inverse base differential is used only over the open chart target. -/
def horizontalCoefficient (A : Lift10 G) (c : Coord G)
    (w : (B × V) × B) : V :=
  let x := c.total.symm w.1
  let b := Function.invFun (baseD c.base (f x)) w.2
  fiberD c.total x (vr (A x b))

lemma horizontalCoefficient_at (A : Lift10 G) (c : Coord G)
    (x : X) (hx : x ∈ c.total.source) (b : B) :
    horizontalCoefficient G A c (c.total x,baseD c.base (f x) b) =
      fiberD c.total x (vr (A x b)) := by
  dsimp only [horizontalCoefficient]
  rw [c.total.left_inv hx,
    Function.leftInverse_invFun (c.base_regular (f x) (c.lies_over x hx)).1 b]

/-- Along a fixed fiber the base velocity is constant. -/
def fiberVelocity (A : Lift10 G) (c : Coord G) (s b : B) : V → V :=
  fun z => horizontalCoefficient G A c ((s,z),b)

/-- The fundamental form on the actual kernel of the real differential. -/
def relativeForm (M : FiberKahlerMetric G) (x : X)
    (u w : (proj G x).ker) : ℝ :=
  M.value x (G.J x u) w

/-- All smooth Kähler coefficient representatives of the given metric. -/
def MetricInChart (M : FiberKahlerMetric G) (c : Coord G)
    (g : B × V → MetricTensor V) : Prop :=
  KahlerOn g c.total.target ∧
  ∀ x ∈ c.total.source, ∀ u w : (proj G x).ker,
    g (c.total x) (fiberD c.total x u.val) (fiberD c.total x w.val) =
      M.value x u w

/-- The slice used in KahlerOn.closed fixes the base coordinate and
retains the full dependence of the metric on the fiber coordinate. -/
theorem sliceMetric_value (g : B × V → MetricTensor V) (s : B) (z : V) :
    sliceMetric g s z = g (s,z) := rfl

/-- The closedness condition of Definition 4.2 applied to the actual
restriction of the chart metric to the fiber over s. -/
theorem MetricInChart.fiberClosed {M : FiberKahlerMetric G} {c : Coord G}
    {g : B × V → MetricTensor V} (hg : MetricInChart G M c g)
    (s : B) (z : V) (hz : (s,z) ∈ c.total.target) (a u w : V) :
    fiberExterior (fun y : V => g (s,y)) z a u w = 0 := by
  have hs : sliceMetric g s = (fun y : V => g (s,y)) :=
    funext (sliceMetric_value g s)
  rw [← hs]
  exact hg.1.closed (s,z) hz a u w

lemma relativeForm_in_chart (M : FiberKahlerMetric G) (c : Coord G)
    {g : B × V → MetricTensor V} (hg : MetricInChart G M c g)
    (x : X) (hx : x ∈ c.total.source) (u w : (proj G x).ker) :
    relativeForm G M x u w =
      g (c.total x) (Complex.I • fiberD c.total x u.val)
        (fiberD c.total x w.val) := by
  unfold relativeForm
  rw [← hg.2 x hx (G.J x u) w, c.fiber_holomorphic x hx u]

/-- Smooth real horizontal lifts with vanishing relative Lie derivative
of ω. Testing constant vertical coordinate vectors determines the tensor.
Every differentiable local real base field is allowed. -/
def PreservesForm (M : FiberKahlerMetric G) (A : Lift10 G) : Prop :=
  ∀ c : Coord G,
    ContDiffOn ℝ ∞ (horizontalCoefficient G A c)
      (c.total.target ×ˢ Set.univ) ∧
    ∀ g : B × V → MetricTensor V, MetricInChart G M c g →
    ∀ p ∈ c.total.target, ∀ b : B → B, DifferentiableAt ℝ b p.1 →
    ∀ u w : V, relativeFormRate g p (b p.1)
      (fiberVelocity G A c p.1 (b p.1)) u w = 0

/-- The vertical Lie derivative of J vanishes. In adapted coordinates
J is multiplication by I, so this is the commutator equation. -/
def PreservesJ (A : Lift10 G) : Prop :=
  ∀ (c : Coord G) (p : B × V), p ∈ c.total.target → ∀ (b : B) (u : V),
    fderiv ℝ (fiberVelocity G A c p.1 b) p.2 (Complex.I • u) =
      Complex.I • fderiv ℝ (fiberVelocity G A c p.1 b) p.2 u

/-- Vanishing relative metric Lie derivative, with no holomorphicity
condition built into the test. -/
def MetricCompatible (M : FiberKahlerMetric G) (A : Lift10 G) : Prop :=
  ∀ (c : Coord G) (g : B × V → MetricTensor V), MetricInChart G M c g →
    ∀ p ∈ c.total.target, ∀ b : B → B, DifferentiableAt ℝ b p.1 →
    ∀ u w : V, metricRate g p (b p.1)
      (fiberVelocity G A c p.1 (b p.1) p.2)
      (fderiv ℝ (fiberVelocity G A c p.1 (b p.1)) p.2) u w = 0

/-- Definition 4.5. A pure (1,0)-connection preserving the fiberwise form. -/
structure SymplecticConnection
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]
    [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
    (d : BundleDolbeault G) (M : FiberKahlerMetric G) where
  lift : Lift10 G
  pure : PureFor G d lift
  preservesForm : PreservesForm G M lift

section Characterizations

variable {d : BundleDolbeault G} {M : FiberKahlerMetric G}

/-- The complexified bundle projection applies the real manifold
 differential of f to each component of a tangent pair. -/
theorem complexProjection_pair (x : X) (u w : RealT B V x) :
    cMap (proj G x) (vec u w) =
      vec (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x u : B)
        (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x w : B) := by
  change cMap (proj G x) (vec u w) = vec (proj G x u) (proj G x w)
  exact (complexificationRules (proj G x) u w Complex.I (0 : B)).2.2.2.1

/-- The real horizontal lift of every (1,0)-connection is a right
inverse of the actual differential of f. The real component of the
base inclusion is exactly b, with no normalization factor. -/
theorem realHorizontal_projects {A : Lift10 G} (h : IsLift10 G A)
    (x : X) (b : B) :
    (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x (vr (A x b)) : B) = b := by
  have hp := h.1 x b
  have hpair := complexificationRules (proj G x) (vr (A x b))
    (vi (A x b)) Complex.I b
  rw [hpair.1 (A x b), complexProjection_pair G x,
    hpair.2.2.2.2.1] at hp
  exact congrArg (fun z : CVec B => vr z) hp

/-- The two components used in the relative Lie derivative are the
base velocity and vertical coefficient of this same real lift. -/
theorem SymplecticConnection.horizontalComponents
    (A : SymplecticConnection G d M) (c : Coord G)
    (x : X) (hx : x ∈ c.total.source) (b : B) :
    (baseD c.base (f x) (proj G x (vr (A.lift x b))),
      fiberD c.total x (vr (A.lift x b))) =
    (baseD c.base (f x) b,
      fiberVelocity G A.lift c (c.total x).1
        (baseD c.base (f x) b) (c.total x).2) := by
  have hp : proj G x (vr (A.lift x b)) = b :=
    realHorizontal_projects G A.pure.1 x b
  rw [hp]
  exact Prod.ext rfl (horizontalCoefficient_at G A.lift c x hx b).symm

private lemma fiberVelocity_diff (A : SymplecticConnection G d M)
    (c : Coord G) {p : B × V} (hp : p ∈ c.total.target) (b : B) :
    DifferentiableAt ℝ (fiberVelocity G A.lift c p.1 b) p.2 := by
  let j : V → (B × V) × B := fun z => ((p.1,z),b)
  have hj : DifferentiableAt ℝ j p.2 := by
    have hs : DifferentiableAt ℝ (fun _ : V => p.1) p.2 := differentiableAt_const p.1
    have hi : DifferentiableAt ℝ (id : V → V) p.2 := differentiableAt_id
    have hb : DifferentiableAt ℝ (fun _ : V => b) p.2 := differentiableAt_const b
    exact (hs.prodMk hi).prodMk hb
  have hu : (c.total.target ×ˢ (Set.univ : Set B)) ∈ 𝓝 (j p.2) :=
    (c.total.open_target.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ b⟩
  have hh : DifferentiableAt ℝ (horizontalCoefficient G A.lift c) (j p.2) :=
    ((A.preservesForm c).1.contDiffAt hu).differentiableAt (by simp)
  exact hh.comp p.2 hj

/-- For a symplectic lift, preserving J is equivalent to preserving g.
The forward direction uses the imported fundamental-form calculation.
The reverse direction uses positive definiteness on each fiber. -/
theorem preservesJ_iff_metricCompatible (A : SymplecticConnection G d M) :
    PreservesJ G A.lift ↔ MetricCompatible G M A.lift := by
  constructor
  · intro h c g hg p hp b hb
    have hc : DifferentiableAt ℂ
        (fiberVelocity G A.lift c p.1 (b p.1)) p.2 :=
      (complexDerivative_iff (fiberVelocity_diff G A c hp (b p.1))).mp
        (h c p hp (b p.1))
    have ho : OmegaAndJAt g p (b p.1)
        (fiberVelocity G A.lift c p.1 (b p.1)) :=
      ⟨hc,(A.preservesForm c).2 g hg p hp b hb⟩
    exact (preserves_iff_omega.mpr ho).2
  · intro h c p hp b
    obtain ⟨g,hg⟩ : ∃ g, MetricInChart G M c g := M.inCharts c
    have hb : DifferentiableAt ℝ (fun _ : B => b) p.1 := differentiableAt_const b
    exact commutes_of_rates hg.1 hp
      ((A.preservesForm c).2 g hg p hp (fun _ => b) hb)
      (h c g hg p hp (fun _ => b) hb)

private lemma preservesJ_iff_fiberHolomorphic (A : SymplecticConnection G d M) :
    PreservesJ G A.lift ↔ ∀ c : Coord G,
      FiberHolomorphic c.total.target (horizontalCoefficient G A.lift c) := by
  constructor
  · intro h c s b z hz
    have hp : (s,z) ∈ c.total.target := hz
    exact ((complexDerivative_iff (fiberVelocity_diff G A c hp b)).mp
      (h c (s,z) hp b)).differentiableWithinAt
  · intro h c p hp b
    apply (complexDerivative_iff (fiberVelocity_diff G A c hp b)).mpr
    have hj : Continuous (fun z : V => (p.1,z)) :=
      continuous_const.prodMk continuous_id
    have hu : IsOpen {z : V | (p.1,z) ∈ c.total.target} :=
      c.total.open_target.preimage hj
    have hz : p.2 ∈ {z : V | (p.1,z) ∈ c.total.target} := hp
    exact (h c p.1 b).differentiableAt (hu.mem_nhds hz)

private lemma dbar_read (A : SymplecticConnection G d M) (c : Coord G)
    {r : (B × V) × B → V} (hr : DbarCoefficient G d c r)
    (x : X) (hx : x ∈ c.total.source) (b : B) :
    readCoord (fiberD c.total x) (barV (A.lift x b)) =
      r (c.total x,baseD c.base (f x) b) := by
  refine hr x hx (baseD c.base (f x) b) (barV (A.lift x b)) ?_
  rw [(baseJacobian G c x hx).2.2.2 b]
  exact A.pure.2 x b

private lemma horizontal_split (A : SymplecticConnection G d M) (c : Coord G)
    {r : (B × V) × B → V} (hr : DbarCoefficient G d c r)
    (x : X) (hx : x ∈ c.total.source) (b : B) :
    horizontalCoefficient G A.lift c (c.total x,baseD c.base (f x) b) =
      readCoord (fiberD c.total x) (A.lift x b) +
        r (c.total x,baseD c.base (f x) b) := by
  rw [horizontalCoefficient_at G A.lift c x hx b,
    ← dbar_read G A c hr x hx b]
  exact (readBlocks (fiberD c.total x) (A.lift x b)).1

private lemma dbar_from_horizontal (A : SymplecticConnection G d M) (c : Coord G)
    {r : (B × V) × B → V} (hr : DbarCoefficient G d c r)
    (w : (B × V) × B) (hw : w.1 ∈ c.total.target) :
    r w = (2 : ℂ)⁻¹ • (horizontalCoefficient G A.lift c w +
      Complex.I • horizontalCoefficient G A.lift c (w.1,Complex.I • w.2)) := by
  obtain ⟨x,hx,b,e⟩ := chartArguments G c w ⟨hw,Set.mem_univ w.2⟩
  rw [← e]
  change r (c.total x,baseD c.base (f x) b) = (2 : ℂ)⁻¹ •
    (horizontalCoefficient G A.lift c (c.total x,baseD c.base (f x) b) +
      Complex.I • horizontalCoefficient G A.lift c
        (c.total x,Complex.I • baseD c.base (f x) b))
  rw [← dbar_read G A c hr x hx b,
    horizontalCoefficient_at G A.lift c x hx b,
    ← map_smul (baseD c.base (f x)) Complex.I b,
    horizontalCoefficient_at G A.lift c x hx (Complex.I • b),
    map_smul (A.lift x) Complex.I b]
  exact (readBlocks (fiberD c.total x) (A.lift x b)).2

/-- The infinitesimal characterization in Definition 4.5. Splitting the
real horizontal coefficient into its complex-linear and conjugate-linear
parts gives relative holomorphicity and the Dolbeault lifting condition. -/
theorem preservesJ_iff_relative (A : SymplecticConnection G d M) :
    PreservesJ G A.lift ↔ RelHol G A.lift ∧ DbarLifting G d := by
  rw [preservesJ_iff_fiberHolomorphic G A]
  constructor
  · intro h
    have hd : DbarLifting G d := by
      intro c
      obtain ⟨r,hs,hr⟩ := d.property.2 c
      refine ⟨r,hs,?_,hr⟩
      intro s b
      have hi := (h c s (Complex.I • b)).const_smul Complex.I
      have hh := ((h c s b).add hi).const_smul ((2 : ℂ)⁻¹)
      apply hh.congr
      intro z hz
      exact dbar_from_horizontal G A c hr ((s,z),b) hz
    refine ⟨?_,hd⟩
    intro c
    obtain ⟨r,hs,hh,hr⟩ := hd c
    refine ⟨fun w => horizontalCoefficient G A.lift c w - r w,
      (A.preservesForm c).1.sub hs,?_,?_⟩
    · intro s b
      exact (h c s b).sub (hh s b)
    · intro x hx b
      simp only [horizontal_split G A c hr x hx b, add_sub_cancel_right]
  · rintro ⟨ha,hd⟩ c s b
    obtain ⟨a,_,hah,har⟩ := ha c
    obtain ⟨r,_,hrh,hr⟩ := hd c
    have he (w : (B × V) × B) (hw : w.1 ∈ c.total.target) :
        horizontalCoefficient G A.lift c w = a w + r w := by
      obtain ⟨x,hx,u,e⟩ := chartArguments G c w ⟨hw,Set.mem_univ w.2⟩
      rw [← e,horizontal_split G A c hr x hx u,har x hx u]
    apply ((hah s b).add (hrh s b)).congr
    intro z hz
    exact he ((s,z),b) hz

/-- The defining predicate is preservation of the relative complex
structure. Both alternative characterizations in Definition 4.5 hold
for this same symplectic lift and prescribed Dolbeault operator. -/
def kahlerCriterion (A : SymplecticConnection G d M) :
    {P : Prop // (P ↔ MetricCompatible G M A.lift) ∧
      (P ↔ RelHol G A.lift ∧ DbarLifting G d)} :=
  ⟨PreservesJ G A.lift,
    ⟨preservesJ_iff_metricCompatible G A, preservesJ_iff_relative G A⟩⟩

end Characterizations

/-- Definition 4.5 on finite-dimensional complex fiber bundles with
smooth real total space and complex base. The extra condition reduces
definitionally to `PreservesJ G symplectic.lift`. -/
structure KahlerConnection
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]
    [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
    (d : BundleDolbeault G) (M : FiberKahlerMetric G) where
  symplectic : SymplecticConnection G d M
  preservesJ : (kahlerCriterion G symplectic).val

/-- The image of symplectic connections in the quotient almost fields. -/
def SymplecticAlmostConnection (d : BundleDolbeault G) (M : FiberKahlerMetric G) :=
  {a : AlmostField G // ∃ A : SymplecticConnection G d M, induce G A.lift = a}

/-- The image of Kähler connections in the same quotient. -/
def KahlerAlmostConnection (d : BundleDolbeault G) (M : FiberKahlerMetric G) :=
  {a : AlmostField G // ∃ A : KahlerConnection G d M,
    induce G A.symplectic.lift = a}

variable {d : BundleDolbeault G} {M : FiberKahlerMetric G}

def SymplecticConnection.toAlmost (A : SymplecticConnection G d M) :
    SymplecticAlmostConnection G d M :=
  ⟨induce G A.lift, ⟨A,rfl⟩⟩

def KahlerConnection.toAlmost (A : KahlerConnection G d M) :
    KahlerAlmostConnection G d M :=
  ⟨induce G A.symplectic.lift, ⟨A,rfl⟩⟩

/-- A Kähler connection preserves the associated fiberwise metric. -/
theorem KahlerConnection.metricCompatible (A : KahlerConnection G d M) :
    MetricCompatible G M A.symplectic.lift :=
  (kahlerCriterion G A.symplectic).property.1.mp A.preservesJ

/-- A Kähler connection belongs to the existing space of pure relatively
holomorphic lifts of its fixed Dolbeault operator. -/
theorem KahlerConnection.pureRelHol (A : KahlerConnection G d M) :
    IsPureRH G d.val A.symplectic.lift ∧ DbarLifting G d := by
  obtain ⟨hr,hd⟩ := (kahlerCriterion G A.symplectic).property.2.mp A.preservesJ
  exact ⟨⟨A.symplectic.pure.1,hr,A.symplectic.pure.2⟩,hd⟩

end ComplexFiberBundle.Geometry.KahlerFibrations

end
