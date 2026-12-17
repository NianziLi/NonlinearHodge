import ComplexFiberBundle.Geometry.Energy.HiggsTangentQuadraticDifferential
import ComplexFiberBundle.Geometry.Energy.GlobalBeltramiPairing
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, lines 2678–2682 and the proof of Proposition 6.25, line 2761.

The total complex structure acts on deformation representatives by
componentwise multiplication by i. We prove the formula for every
semiharmonic representative with base coefficient iμ. At the fixed
stable pair one uses its harmonic compact reduction and takes the given
representative of the second isomonodromic lift. The calculation uses
only the semiharmonic equations and hence works for arbitrary fixed
Higgs coefficients and compact reduction.
-/

noncomputable section

open scoped ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
  {j : CurveAtlas X ι}

/-- Scalar multiplication of Beltrami differentials in curve coordinates. -/
def scaleBeltrami (c : ℂ) (m : BeltramiRep j) : BeltramiRep j where
  v i z := c * m.v i z
  smooth i z hz := by
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    exact hc.mul (m.smooth i z hz)
  law i k x hi hk := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      congrArg (fun a : ℂ => c * a) (m.law i k x hi hk)

def minusBeltrami (m : BeltramiRep j) : BeltramiRep j :=
  scaleBeltrami (-1) m

theorem minusBeltrami_apply (m : BeltramiRep j) (i : ι) (z : ℂ) :
    (minusBeltrami m).v i z = -m.v i z :=
  neg_one_mul (m.v i z)

private theorem beltrami_ext {m n : BeltramiRep j} (h : m.v = n.v) : m = n := by
  rcases m with ⟨a, ha, ea⟩
  rcases n with ⟨b, hb, eb⟩
  change a = b at h
  subst b
  rfl

theorem beltramiSquare (m : BeltramiRep j) :
    scaleBeltrami Complex.I (scaleBeltrami Complex.I m) = minusBeltrami m := by
  apply beltrami_ext
  funext i z
  change Complex.I * (Complex.I * m.v i z) = (-1 : ℂ) * m.v i z
  rw [← mul_assoc, Complex.I_mul_I]

private def zeroBeltrami (j : CurveAtlas X ι) : BeltramiRep j where
  v _ _ := 0
  smooth _ _ _ := contDiffAt_const
  law i k x hi hk := by simp only [mul_zero]

private def addBeltrami (m n : BeltramiRep j) : BeltramiRep j where
  v i z := m.v i z + n.v i z
  smooth i z hz := (m.smooth i z hz).add (n.smooth i z hz)
  law i k x hi hk := by
    rw [mul_add, mul_add, m.law i k x hi hk, n.law i k x hi hk]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

/-- A compact reduction in adjoint frames. The fixed compact real form
is specified by its conjugation and invariant bilinear pairing. The
maps `frame` take compact coordinates to holomorphic coordinates.
The transition between two compact frames commutes with conjugation.
Smoothness is tested in the finite-dimensional linear coordinates. -/
structure CompactReduction (J : AdjointFrames j L) where
  pair : L ≃ₗ[ℂ] (L →ₗ[ℂ] ℂ)
  symmetric : ∀ u v : L, pair u v = pair v u
  adInvariant : ∀ u v w : L, pair ⁅u, v⁆ w + pair v ⁅u, w⁆ = 0
  cartan : L ≃ₛₗ[starRingEnd ℂ] L
  square : ∀ u : L, cartan (cartan u) = u
  cartanLie : ∀ u v : L, cartan ⁅u, v⁆ = ⁅cartan u, cartan v⁆
  cartanReal : ∀ u v : L,
    pair (cartan u) (cartan v) = (starRingEnd ℂ) (pair u v)
  positive : ∀ u : L, u ≠ 0 → 0 < (pair u (-cartan u)).re
  frame : ι → ℂ → (L ≃ₗ[ℂ] L)
  frameSmooth : ∀ i z, z ∈ (j.e i).target → ∀ (u : L) (l : L →ₗ[ℂ] ℂ),
    ContDiffAt ℝ ∞ (fun w => l (frame i w u)) z
  inverseSmooth : ∀ i z, z ∈ (j.e i).target → ∀ (u : L) (l : L →ₗ[ℂ] ℂ),
    ContDiffAt ℝ ∞ (fun w => l ((frame i w).symm u)) z
  frameLie : ∀ i z, z ∈ (j.e i).target → ∀ u v : L,
    frame i z ⁅u, v⁆ = ⁅frame i z u, frame i z v⁆
  framePair : ∀ i z, z ∈ (j.e i).target → ∀ u v : L,
    pair (frame i z u) (frame i z v) = pair u v
  transitionPair : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ u v : L, pair (J.g i k x u) (J.g i k x v) = pair u v
  compactTransition : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ u : L,
      cartan ((frame i (j.e i x)).symm (J.g i k x (frame k (j.e k x) u))) =
        (frame i (j.e i x)).symm (J.g i k x (frame k (j.e k x) (cartan u)))

/-- Transport negative Cartan conjugation from a compact frame. -/
def CompactReduction.adj (R : CompactReduction J) (i : ι) (z : ℂ) (u : L) : L :=
  R.frame i z (-R.cartan ((R.frame i z).symm u))

theorem CompactReduction.adj_adj (R : CompactReduction J) (i : ι) (z : ℂ) (u : L) :
    R.adj i z (R.adj i z u) = u := by
  unfold CompactReduction.adj
  rw [LinearEquiv.symm_apply_apply, map_neg R.cartan, R.square, neg_neg,
    LinearEquiv.apply_symm_apply]

/-- The fixed Higgs field together with its compact reduction. For the
stable pair in the paper one takes the harmonic compact reduction. -/
structure HiggsData (J : AdjointFrames j L) where
  H : HiggsField J
  reduction : CompactReduction J

def HiggsData.dag (P : HiggsData J) (i : ι) (z : ℂ) :
    L ≃ₛₗ[starRingEnd ℂ] L where
  toFun := P.reduction.adj i z
  invFun := P.reduction.adj i z
  left_inv := P.reduction.adj_adj i z
  right_inv := P.reduction.adj_adj i z
  map_add' := by
    intro u v
    change P.reduction.adj i z (u + v) =
      P.reduction.adj i z u + P.reduction.adj i z v
    unfold CompactReduction.adj
    rw [map_add, map_add, neg_add_rev, map_add, add_comm]
  map_smul' := by
    intro c u
    change P.reduction.adj i z (c • u) =
      (starRingEnd ℂ) c • P.reduction.adj i z u
    unfold CompactReduction.adj
    rw [map_smul, map_smulₛₗ, ← smul_neg, map_smul]

theorem dag_square (P : HiggsData J) (i : ι) (z : ℂ) (u : L) :
    P.dag i z (P.dag i z u) = u :=
  P.reduction.adj_adj i z u

/-- The induced adjoint is independent of the compact frame. -/
theorem dag_glue (P : HiggsData J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (u : L) :
    P.dag i (j.e i x) (J.g i k x u) =
      J.g i k x (P.dag k (j.e k x) u) := by
  let R := P.reduction
  have h := R.compactTransition i k x hi hk ((R.frame k (j.e k x)).symm u)
  rw [LinearEquiv.apply_symm_apply] at h
  change R.adj i (j.e i x) (J.g i k x u) = J.g i k x (R.adj k (j.e k x) u)
  unfold CompactReduction.adj
  rw [h]
  simp only [map_neg, LinearEquiv.apply_symm_apply]

/-- The Hermitian metric, viewed as the conjugate-linear lowering of
an adjoint vector to a holomorphic-dual covector. -/
def fiberMetric (P : HiggsData J) (i : ι) (z : ℂ) (u : L) : L →ₗ[ℂ] ℂ :=
  P.reduction.pair (P.dag i z u)

theorem fiberMetric_frame (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u v : L) :
    fiberMetric P i z u v =
      P.reduction.pair ((P.reduction.frame i z).symm v)
        (-P.reduction.cartan ((P.reduction.frame i z).symm u)) := by
  let R := P.reduction
  have h := R.framePair i z hz ((R.frame i z).symm v)
    (-R.cartan ((R.frame i z).symm u))
  rw [LinearEquiv.apply_symm_apply] at h
  exact (R.symmetric (P.dag i z u) v).trans h

theorem fiberMetric_pos (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u : L) (hu : u ≠ 0) :
    0 < (fiberMetric P i z u u).re := by
  rw [fiberMetric_frame P i z hz]
  apply P.reduction.positive
  intro h
  apply hu
  simpa only [LinearEquiv.apply_symm_apply, map_zero] using
    congrArg (fun w : L => P.reduction.frame i z w) h

theorem fiberMetric_symm (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u v : L) :
    fiberMetric P i z u v = (starRingEnd ℂ) (fiberMetric P i z v u) := by
  let R := P.reduction
  have h (a b : L) : R.pair b (-R.cartan a) =
      (starRingEnd ℂ) (R.pair a (-R.cartan b)) := by
    rw [map_neg, map_neg, map_neg, ← R.cartanReal, R.square,
      R.symmetric b (R.cartan a)]
  rw [fiberMetric_frame P i z hz, fiberMetric_frame P i z hz]
  exact h _ _

theorem fiberMetric_glue (P : HiggsData J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (u v : L) :
    fiberMetric P i (j.e i x) (J.g i k x u) (J.g i k x v) =
      fiberMetric P k (j.e k x) u v := by
  unfold fiberMetric
  rw [dag_glue P i k x hi hk, P.reduction.transitionPair i k x hi hk]

variable {P : HiggsData J}

/-- In a holomorphic frame, ∂ₐf = (∂̄(f*))*. -/
def ChernAt (P : HiggsData J) (i : ι) (f : ℂ → L) (z : ℂ) (d : L) : Prop :=
  DbarAt (fun w => P.dag i w (f w)) z (P.dag i z d)

/-- The metric characterization of the Chern connection in a holomorphic
frame is ∂̄(h(f,·)) = h(∂ₐf,·). We test this dual-valued Dolbeault
equation in every constant linear identification of the dual with L.
For the converse the invariant pairing supplies such an identification. -/
theorem chernAt_iff_metric (P : HiggsData J) (i : ι) (f : ℂ → L)
    (z : ℂ) (d : L) :
    ChernAt P i f z d ↔
      ∀ A : (L →ₗ[ℂ] ℂ) ≃ₗ[ℂ] L,
        DbarAt (fun w => A (fiberMetric P i w (f w))) z
          (A (fiberMetric P i z d)) := by
  constructor
  · intro h A l
    exact h (l.comp (A.toLinearMap.comp P.reduction.pair.toLinearMap))
  · intro h
    have e := h P.reduction.pair.symm
    simp only [fiberMetric, LinearEquiv.symm_apply_apply] at e
    exact e

private theorem ChernAt.zero (P : HiggsData J) (i : ι) (z : ℂ) :
    ChernAt P i (fun _ => (0 : L)) z 0 := by
  unfold ChernAt
  simp only [map_zero]
  exact DbarAt.zero z

private theorem ChernAt.add {i : ι} {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : ChernAt P i f z a) (hg : ChernAt P i g z b) :
    ChernAt P i (fun w => f w + g w) z (a + b) := by
  unfold ChernAt at hf hg ⊢
  simp only [map_add]
  exact DbarAt.add hf hg

theorem ChernAt.scale {i : ι} {f : ℂ → L} {z : ℂ} {d : L}
    (h : ChernAt P i f z d) (c : ℂ) :
    ChernAt P i (fun w => c • f w) z (c • d) := by
  unfold ChernAt at h ⊢
  simp only [map_smulₛₗ]
  exact DbarAt.scale h ((starRingEnd ℂ) c)

private theorem bracket_add (a b d : L) :
    ⁅a, b + d⁆ = ⁅a, b⁆ + ⁅a, d⁆ :=
  map_add (LieAlgebra.ad ℂ L a) b d

private theorem bracket_scale (a b : L) (c : ℂ) :
    ⁅a, c • b⁆ = c • ⁅a, b⁆ :=
  map_smul (LieAlgebra.ad ℂ L a) c b

/-- The coefficient q = Φ/(2i) occurring in D″. -/
def higgsPart (P : HiggsData J) (i : ι) (z : ℂ) : L :=
  higgsFactor • P.H.a i z

/-- The coefficient q* occurring in D′. -/
def adjointPart (P : HiggsData J) (i : ι) (z : ℂ) : L :=
  P.dag i z (higgsPart P i z)

def beltramiHiggs (P : HiggsData J) (m : BeltramiRep j) (i : ι) (z : ℂ) : L :=
  m.v i z • higgsPart P i z

/-- The linearized joint Higgs equation ∂̄ψ = [q,β] + ∂ₐ(qμ). -/
def DeformationEquation (P : HiggsData J) (m : BeltramiRep j)
    (β : forms J star) (ψ : forms J id) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ d : L,
    ChernAt P i (beltramiHiggs P m i) z d ∧
    DbarAt (ψ.val i) z (⁅higgsPart P i z, β.val i z⁆ + d)

/-- The semiharmonic representative also satisfies ∂ₐβ = [q*,ψ]. -/
structure Semiharmonic (P : HiggsData J) (m : BeltramiRep j)
    (β : forms J star) (ψ : forms J id) : Prop where
  closed : DeformationEquation P m β ψ
  gauge : ∀ i z, z ∈ (j.e i).target →
    ChernAt P i (β.val i) z ⁅adjointPart P i z, ψ.val i z⁆

private theorem scaleEquation (c : ℂ) {m : BeltramiRep j}
    {β : forms J star} {ψ : forms J id} (h : DeformationEquation P m β ψ) :
    DeformationEquation P (scaleBeltrami c m) (c • β) (c • ψ) := by
    intro i z hz
    obtain ⟨d, hd, he⟩ := h i z hz
    refine ⟨c • d, ?_, ?_⟩
    · have hc : beltramiHiggs P (scaleBeltrami c m) i =
          fun t => c • beltramiHiggs P m i t := by
        funext t
        exact mul_smul c (m.v i t) (higgsPart P i t)
      rw [hc]
      exact ChernAt.scale hd c
    · change DbarAt (fun t => c • ψ.val i t) z
        (⁅higgsPart P i z, c • β.val i z⁆ + c • d)
      rw [bracket_scale, ← smul_add]
      exact DbarAt.scale he c

/-- Both equations are preserved by simultaneous complex scaling,
including the Beltrami contraction in the first equation. -/
theorem scaleSemiharmonic (c : ℂ) {m : BeltramiRep j}
    {β : forms J star} {ψ : forms J id} (h : Semiharmonic P m β ψ) :
    Semiharmonic P (scaleBeltrami c m) (c • β) (c • ψ) := by
  constructor
  · exact scaleEquation c h.closed
  · intro i z hz
    change ChernAt P i (fun t => c • β.val i t) z
      ⁅adjointPart P i z, c • ψ.val i z⁆
    rw [bracket_scale]
    exact ChernAt.scale (h.gauge i z hz) c

private theorem semiharmonicZero (P : HiggsData J) :
    Semiharmonic P (zeroBeltrami j) 0 0 := by
  constructor
  · intro i z hz
    refine ⟨0, ?_, ?_⟩
    · have he : beltramiHiggs P (zeroBeltrami j) i = fun _ => (0 : L) := by
        funext t
        exact zero_smul ℂ (higgsPart P i t)
      rw [he]
      exact ChernAt.zero P i z
    · change DbarAt (fun _ => (0 : L)) z (⁅higgsPart P i z, (0 : L)⁆ + 0)
      rw [lie_zero, add_zero]
      exact DbarAt.zero z
  · intro i z hz
    change ChernAt P i (fun _ => (0 : L)) z ⁅adjointPart P i z, (0 : L)⁆
    rw [lie_zero]
    exact ChernAt.zero P i z

private theorem semiharmonicAdd {m n : BeltramiRep j}
    {β γ : forms J star} {ψ χ : forms J id}
    (h : Semiharmonic P m β ψ) (k : Semiharmonic P n γ χ) :
    Semiharmonic P (addBeltrami m n) (β + γ) (ψ + χ) := by
  constructor
  · intro i z hz
    obtain ⟨d, hd, hp⟩ := h.closed i z hz
    obtain ⟨e, he, hq⟩ := k.closed i z hz
    refine ⟨d + e, ?_, ?_⟩
    · have hc : beltramiHiggs P (addBeltrami m n) i =
          fun t => beltramiHiggs P m i t + beltramiHiggs P n i t := by
        funext t
        exact add_smul (m.v i t) (n.v i t) (higgsPart P i t)
      rw [hc]
      exact ChernAt.add hd he
    · change DbarAt (fun t => ψ.val i t + χ.val i t) z
        (⁅higgsPart P i z, β.val i z + γ.val i z⁆ + (d + e))
      rw [bracket_add, add_add_add_comm]
      exact DbarAt.add hp hq
  · intro i z hz
    change ChernAt P i (fun t => β.val i t + γ.val i t) z
      ⁅adjointPart P i z, ψ.val i z + χ.val i z⁆
    rw [bracket_add]
    exact ChernAt.add (h.gauge i z hz) (k.gauge i z hz)

/-- The complex vector space of semiharmonic triples. The Beltrami
coefficient retains its smoothness and transition law through the
witness m. The other two entries are global adjoint-valued forms. -/
def semiharmonicTriples (P : HiggsData J) :
    Submodule ℂ ((ι → ℂ → ℂ) × (forms J star) × (forms J id)) where
  carrier := {w | ∃ (m : BeltramiRep j) (β : forms J star) (ψ : forms J id),
    Semiharmonic P m β ψ ∧ w = (m.v, β, ψ)}
  zero_mem' := by
    exact ⟨zeroBeltrami j, 0, 0, semiharmonicZero P, rfl⟩
  add_mem' := by
    intro u v hu hv
    rcases hu with ⟨m, β, ψ, h, rfl⟩
    rcases hv with ⟨n, γ, χ, k, rfl⟩
    exact ⟨addBeltrami m n, β + γ, ψ + χ, semiharmonicAdd h k, rfl⟩
  smul_mem' := by
    intro c u hu
    rcases hu with ⟨m, β, ψ, h, rfl⟩
    exact ⟨scaleBeltrami c m, c • β, c • ψ, scaleSemiharmonic c h, rfl⟩

def representative {m : BeltramiRep j} {β : forms J star} {ψ : forms J id}
    (h : Semiharmonic P m β ψ) : semiharmonicTriples P :=
  ⟨(m.v, β, ψ), ⟨m, β, ψ, h, rfl⟩⟩

/-- The total complex structure of lines 2678–2679 on semiharmonic
representatives. The submodule structure uses `scaleSemiharmonic` to
establish preservation of both differential equations. -/
def totalComplex (P : HiggsData J) : Module.End ℂ (semiharmonicTriples P) :=
  Complex.I • (LinearMap.id : Module.End ℂ (semiharmonicTriples P))

theorem totalComplex_square (P : HiggsData J) (w : semiharmonicTriples P) :
    totalComplex P (totalComplex P w) = -w := by
  change Complex.I • (Complex.I • w) = -w
  rw [smul_smul, Complex.I_mul_I]
  exact neg_one_smul ℂ w

/-- Recover the smooth Beltrami differential carried by a triple. -/
def curvePart (w : semiharmonicTriples P) : BeltramiRep j where
  v := w.val.1
  smooth := by
    rcases w.property with ⟨m, β, ψ, _, hw⟩
    rw [hw]
    exact m.smooth
  law := by
    rcases w.property with ⟨m, β, ψ, _, hw⟩
    rw [hw]
    exact m.law

theorem curvePart_representative {m : BeltramiRep j}
    {β : forms J star} {ψ : forms J id} (h : Semiharmonic P m β ψ) :
    curvePart (representative h) = m := rfl

private def scaleField (c : ℂ) (V : TangentField j) : TangentField j where
  v i z := c * V.v i z
  smooth i z hz := by
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    exact hc.mul (V.smooth i z hz)
  law i k x hi hk := by
    rw [mul_left_comm (j.jac i k x) c, V.law i k x hi hk]

private theorem exactRep_scale (c : ℂ) (V : TangentField j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (exactRep (scaleField c V)).v i z = c * (exactRep V).v i z := by
  change delBar (fun t => c * V.v i t) z = c * delBar (V.v i) z
  have hf : DifferentiableAt ℝ (V.v i) z :=
    (V.smooth i z hz).differentiableAt (by simp)
  let T : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hd : HasFDerivAt (fun t => c * V.v i t)
      (T.comp (fderiv ℝ (V.v i) z)) z :=
    T.hasFDerivAt.comp z hf.hasFDerivAt
  unfold delBar
  rw [hd.fderiv]
  change (2 : ℂ)⁻¹ * (c * fderiv ℝ (V.v i) z 1 +
      Complex.I * (c * fderiv ℝ (V.v i) z Complex.I)) =
    c * ((2 : ℂ)⁻¹ * (fderiv ℝ (V.v i) z 1 +
      Complex.I * fderiv ℝ (V.v i) z Complex.I))
  rw [mul_left_comm Complex.I c, ← mul_add, mul_left_comm ((2 : ℂ)⁻¹) c]

/-- Multiplication by i on the project's real tangent classes of the
curve. Scaling the infinitesimal coordinate field proves independence
of the Beltrami representative. -/
def baseComplex (j : CurveAtlas X ι) : RealTangent j → RealTangent j :=
  Quot.lift (fun m : BeltramiRep j => classOf (scaleBeltrami Complex.I m)) (by
    intro m n h
    obtain ⟨V, hV⟩ := h
    have hs : RepChange (scaleBeltrami Complex.I m)
        (scaleBeltrami Complex.I n) := by
      refine ⟨scaleField Complex.I V, ?_⟩
      intro i z hz
      change Complex.I * n.v i z = Complex.I * m.v i z +
        (exactRep (scaleField Complex.I V)).v i z
      rw [hV i z hz, mul_add, exactRep_scale Complex.I V i z hz]
    exact Quot.sound hs)

/-- The base class of a rotated triple is the rotation of its base class. -/
theorem curvePart_totalComplex (w : semiharmonicTriples P) :
    classOf (curvePart (totalComplex P w)) =
      baseComplex j (classOf (curvePart w)) := rfl

/-- The representative formula applies to every semiharmonic triple. -/

theorem totalComplex_onRepresentative {m : BeltramiRep j}
    {β : forms J star} {ψ : forms J id} (h : Semiharmonic P m β ψ) :
    totalComplex P (representative h) =
      representative (scaleSemiharmonic Complex.I h) := rfl

/-- Li–Sheng, proof of Proposition 6.25, line 2761. Apply this to the
supplied semiharmonic representative (iμ, β₂, ψ₂) of ℓ_[iμ]. By the
componentwise definition of the total complex structure, the left side
of the representative equality represents Iℓ_[iμ]. The result gives
its semiharmonic representative (−μ, iβ₂, iψ₂) and its base class.
The same calculation holds for every representative satisfying the two
semiharmonic equations, independently of the choice of horizontal lift. -/
theorem rotateSemiharmonicLift (P : HiggsData J) (μ : BeltramiRep j)
    (β₂ : forms J star) (ψ₂ : forms J id)
    (h₂ : Semiharmonic P (scaleBeltrami Complex.I μ) β₂ ψ₂) :
    ∃ hr : Semiharmonic P (minusBeltrami μ) (Complex.I • β₂) (Complex.I • ψ₂),
      totalComplex P (representative h₂) = representative hr ∧
      classOf (curvePart (totalComplex P (representative h₂))) =
        classOf (minusBeltrami μ) := by
  rw [← beltramiSquare μ]
  exact ⟨scaleSemiharmonic Complex.I h₂, totalComplex_onRepresentative h₂,
    curvePart_totalComplex (representative h₂)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

end