import ComplexFiberBundle.Geometry.HarmonicMetrics.AdaptedMetric
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Abel

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open NzLean.NonlinearHarmonicMetrics.Definition55
open scoped Manifold Topology ContDiff BigOperators

namespace NzLean.NonlinearHarmonicMetrics.Definition56

universe u

variable {S : ComplexManifold.{u}} {f : ComplexFamily S}

/- Li–Sheng, arXiv:2602.13838v3, Nonlinear Higgs bundles,
Definition 5.6 (def:comp_conj_higgs), source line 1874.

The geometric inputs are those of the imported Definition 5.5. The
following equalities expose the underlying real product coordinates,
the transported complex structures, and the metric convention used by
that implementation. The real bundle is retained as an explicit choice
because it determines the conjugation. -/

/-- Real smoothness of both directions of each fiber trivialization. -/
theorem realDiffeomorphism_iff (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) :
    letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    RealDiffeomorphism X Y e ↔
      ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model) ∞ (fun x : X.carrier => e x) ∧
      ContMDiff 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) ∞ (fun y : Y.carrier => e.symm y) :=
  Iff.rfl

/-- The transition functions are jointly smooth in the base parameter
and the fiber point on the whole overlap. -/
theorem smoothChange_iff (B Y : ComplexManifold.{u}) (U : Set B.carrier)
    (t : B.carrier × Y.carrier → Y.carrier) :
    letI : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    SmoothChange B Y U t ↔
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ, B.model) 𝓘(ℝ, Y.model))
        𝓘(ℝ, Y.model) ∞ t {q | q.1 ∈ U} :=
  Iff.rfl

/-- Joint smoothness used for the vertical complex structure, the
transported metric coefficients, and the vertical field components.
A representative is constrained only on its product coordinate domain. -/
theorem smoothCoordinate_iff (B Y : ComplexManifold.{u})
    (U : Set B.carrier) (p : Y.carrier)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : (s : B.carrier) → s ∈ U → Y.model → E) :
    letI : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    SmoothCoordinate B Y U p (E := E) c ↔
      ∃ t : B.carrier × Y.model → E,
        ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ, B.model) 𝓘(ℝ, Y.model))
          𝓘(ℝ, E) ∞ t {q | q.1 ∈ U ∧ q.2 ∈ (chartAt Y.model p).target} ∧
        ∀ (s : B.carrier) (hs : s ∈ U) (z : Y.model),
          z ∈ (chartAt Y.model p).target → t (s, z) = c s hs z :=
  Iff.rfl

/-- The point of the original fiber in the inverse product chart. -/
theorem fiberPoint_eq (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z : Y.model) :
    fiberPoint X Y e p z = e.symm ((chartAt Y.model p).symm z) := rfl

/-- The tangent map from real product coordinates to the original fiber. -/
theorem toFiber_eq (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z a : Y.model) :
    letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    toFiber X Y e p z a =
      mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model)
        (fun w : Y.model => e.symm ((chartAt Y.model p).symm w)) z a := rfl

/-- The forward real chart differential used for vertical fields. -/
theorem fromFiber_eq (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z : Y.model) (v : X.model) :
    letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    fromFiber X Y e p z v =
      mfderiv 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model)
        (fun x : X.carrier => chartAt Y.model p (e x))
        (e.symm ((chartAt Y.model p).symm z)) v := rfl

/-- Unfolding productJ and its verticalJ evaluates the intrinsic complex
structure as multiplication by i between the two real differentials. -/
theorem productJ_eq (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z a : Y.model) :
    productJ X Y e p z a =
      fromFiber X Y e p z (Complex.I • toFiber X Y e p z a) := rfl

/-- Smooth variation of the transported integrable complex structures
in the actual family. Each fiber has its own complex manifold atlas. -/
theorem smoothFamilyJ (F : ComplexFamily S) :
    ∀ (i : S.carrier) (p : F.typical.carrier) (a : F.typical.model),
      SmoothCoordinate S F.typical (F.patch i) p (E := F.typical.model)
        (fun s hs z =>
          fromFiber (F.fiber s) F.typical (F.trivialize i s hs) p z
            (Complex.I • toFiber (F.fiber s) F.typical
              (F.trivialize i s hs) p z a)) :=
  F.smoothJ

/-- The actual fiberwise metric is jointly smooth after pulling back
both tangent arguments by the inverse real fiber coordinate map. -/
theorem smoothFamilyMetric (m : FiberwiseKahlerMetric f) :
    ∀ (i : S.carrier) (p : f.typical.carrier) (a b : f.typical.model),
      SmoothCoordinate S f.typical (f.patch i) p (E := ℂ) (fun s hs z =>
        let e := f.trivialize i s hs
        (m.form s).eval (e.symm ((chartAt f.typical.model p).symm z),
          toFiber (f.fiber s) f.typical e p z a,
          toFiber (f.fiber s) f.typical e p z b)) :=
  m.smooth

/-- The imported complex manifold structure has a finite-dimensional
complex model and a Hausdorff second countable complex manifold atlas. -/
theorem forallComplexManifold_iff (P : ComplexManifold.{u} → Prop) :
    (∀ Y : ComplexManifold.{u}, P Y) ↔
      ∀ (X E : Type u) [n : NormedAddCommGroup E] [c : NormedSpace ℂ E]
        [d : FiniteDimensional ℂ E] [t : TopologicalSpace X] [a : ChartedSpace E X]
        [m : IsManifold 𝓘(ℂ, E) ⊤ X] [h : T2Space X] [b : SecondCountableTopology X],
        P { carrier := X, model := E, normModel := n, complexModel := c,
            finiteModel := d, topology := t, charted := a, smoothAtlas := m,
            hausdorff := h, countableBasis := b } := by
  constructor
  · intro H X E n c d t a m h b
    exact H _
  · intro H Y
    exact @H Y.carrier Y.model Y.normModel Y.complexModel Y.finiteModel
      Y.topology Y.charted Y.smoothAtlas Y.hausdorff Y.countableBasis

/-- The differentiable-family presentation of the complex fiber bundle.
The total space is the disjoint union of the fibers. Surjectivity gives
nonempty fibers. Ordered pairs of patches supply both directions of
each transition. The equalities above unpack the real coordinate tests. -/
theorem familyPresentation_iff (Y : S.carrier → ComplexManifold.{u})
    (T : ComplexManifold.{u}) :
    (∃ F : ComplexFamily S, F.fiber = Y ∧ F.typical = T) ↔
      Function.Surjective (fun x : (Σ s : S.carrier, (Y s).carrier) => x.1) ∧
      ∃ U : S.carrier → Set S.carrier,
        (∀ i, IsOpen (U i)) ∧ (∀ i, i ∈ U i) ∧
        ∃ e : (i s : S.carrier) → s ∈ U i → ((Y s).carrier ≃ T.carrier),
          (∀ (i s : S.carrier) (hi : s ∈ U i),
            RealDiffeomorphism (Y s) T (e i s hi)) ∧
          (∀ i j : S.carrier, ∃ t : S.carrier × T.carrier → T.carrier,
            SmoothChange S T (U i ∩ U j) t ∧
            ∀ (s : S.carrier) (hi : s ∈ U i) (hj : s ∈ U j) (y : T.carrier),
              t (s, y) = e j s hj ((e i s hi).symm y)) ∧
          ∀ (i : S.carrier) (p : T.carrier) (a : T.model),
            SmoothCoordinate S T (U i) p (E := T.model) (fun s hs z =>
              productJ (Y s) T (e i s hs) p z a) := by
  constructor
  · rintro ⟨F, rfl, rfl⟩
    refine ⟨?_, F.patch, F.patchOpen, F.covers, F.trivialize,
      F.fiberSmooth, F.overlaps, F.smoothJ⟩
    intro s
    obtain ⟨x⟩ := F.fiberNonempty s
    exact ⟨⟨s, x⟩, rfl⟩
  · rintro ⟨hπ, U, ho, hc, e, hd, ht, hJ⟩
    have hn : ∀ s : S.carrier, Nonempty (Y s).carrier := by
      intro s
      rcases hπ s with ⟨⟨t, y⟩, he⟩
      change t = s at he
      subst s
      exact ⟨y⟩
    let F : ComplexFamily S :=
      { baseFinite := S.finiteModel
        fiber := Y
        fiberFinite := fun s => (Y s).finiteModel
        fiberNonempty := hn
        typical := T
        typicalFinite := T.finiteModel
        patch := U
        patchOpen := ho
        covers := hc
        trivialize := e
        fiberSmooth := hd
        overlaps := ht
        smoothJ := hJ }
    exact ⟨F, rfl, rfl⟩

/-- The common finite dimension of the base tangent spaces. -/
theorem baseTangentDimension (F : ComplexFamily S) :
    ∃ n : ℕ, ∀ s : S.carrier,
      FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, S.model) s) ∧
      Module.finrank ℂ (TangentSpace 𝓘(ℂ, S.model) s) = n :=
  ⟨Module.finrank ℂ S.model, fun _ => ⟨F.baseFinite, rfl⟩⟩

/-- Ambient fields are actual sections over the entire fiber. -/
theorem fiberField_as_sections (Y : ComplexManifold.{u}) :
    FiberField Y = ((y : Y.carrier) → TangentSpace 𝓘(ℂ, Y.model) y) := rfl

/-- The components of a field are its pushforward by the holomorphic
chart differential at the inverse image of the coordinate point. -/
theorem chartComponents (Y : ComplexManifold.{u}) (p : Y.carrier)
    (V : FiberField Y) (z : Y.model) :
    fieldInChart Y p V z =
      mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
        (fun y : Y.carrier => chartAt Y.model p y)
        ((chartAt Y.model p).symm z) (V ((chartAt Y.model p).symm z)) := rfl

/-- The Hermitian tensor is complex linear in its second argument.
Its imaginary part is closed in every holomorphic parametrization. -/
theorem kahlerInCoordinates_iff (Y : ComplexManifold.{u})
    (form : SuspendedMetric.Tensor Y) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    SuspendedMetric.Kahler Y form ↔
      ((∀ (y : Y.carrier) (a b c : Y.model),
          form.eval (y,a,b+c) = form.eval (y,a,b) + form.eval (y,a,c)) ∧
        (∀ (z : ℂ) (y : Y.carrier) (a b : Y.model),
          form.eval (y,a,z • b) = z * form.eval (y,a,b)) ∧
        (∀ (y : Y.carrier) (a b : Y.model),
          form.eval (y,a,b) = star (form.eval (y,b,a))) ∧
        (∀ (y : Y.carrier) (a : Y.model),
          a ≠ 0 → 0 < (form.eval (y,a,a)).re)) ∧
      (∀ O : Set Y.model, IsOpen O → ∀ φ : Y.model → Y.carrier,
        MDifferentiableOn 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) φ O →
        ∀ u v : Y.model, ContDiffOn ℝ ∞ (SuspendedMetric.coefficient Y form φ u v) O) ∧
      ∀ O : Set Y.model, IsOpen O → ∀ φ : Y.model → Y.carrier,
        MDifferentiableOn 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) φ O →
        ∀ x : Y.model, x ∈ O → ∀ u v w : Y.model,
          fderiv ℝ (fun z => (SuspendedMetric.coefficient Y form φ v w z).im) x u +
          fderiv ℝ (fun z => (SuspendedMetric.coefficient Y form φ w u z).im) x v +
          fderiv ℝ (fun z => (SuspendedMetric.coefficient Y form φ u v z).im) x w = 0 := by
  constructor
  · intro h
    refine ⟨(positiveHermitian_iff Y form).mp h.toPositiveHermitian, ?_, ?_⟩
    · intro O hO φ hφ u v
      exact h.smooth hO φ hφ u v
    · intro O hO φ hφ x hx u v w
      exact h.closed hO φ hφ x hx u v w
  · rintro ⟨hp, hs, hc⟩
    refine ⟨(positiveHermitian_iff Y form).mpr hp, ?_, ?_⟩
    · intro O hO φ hφ u v
      exact hs O hO φ hφ u v
    · intro O hO φ hφ x hx u v w
      exact hc O hO φ hφ x hx u v w

/- The paragraph immediately after the proof of lem:space_Kah_conn in
Li–Sheng explicitly reads

  Given a holomorphic vector field $v\in H^0(Y,TY)$, let
  $v_\RR:=v+\bar{v}$ be its real part.

The following display defines

  \mathfrak{aut}(Y,\omega_Y):=\{v\in H^0(Y,TY)\mid
    v_\RR \text{ is Killing}\}.

This is the infinitesimal convention even for noncompact fibers.
Completeness in the subsequent proposition concerns the converse for
a Kähler connection. It is absent from this definition of the algebra.
In holomorphic coordinates the real field v + v̄ acts on holomorphic
coordinates by the components of v. The three summands below are the
Lie derivative of the real metric on fixed coordinate vectors. -/
theorem mem_infinitesimalAut_iff (Y : ComplexManifold.{u})
    (form : SuspendedMetric.Tensor Y) (V : FiberField Y) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    V ∈ infinitesimalAut Y form ↔
      (∀ p : Y.carrier,
        DifferentiableOn ℂ (fieldInChart Y p V) (chartAt Y.model p).target) ∧
      ∀ (p : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model p).target →
        ∀ a b : Y.model,
          let W := fieldInChart Y p V
          let g := fun (x u v : Y.model) =>
            (SuspendedMetric.coefficient Y form (chartAt Y.model p).symm u v x).re
          fderiv ℝ (fun x => g x a b) z (W z) +
            g z (fderiv ℝ W z a) b + g z a (fderiv ℝ W z b) = 0 :=
  Iff.rfl

/-- Adaptedness with the specified smooth real bundle of Definition 5.5. -/
def AdaptedWith (θ : RelativeHiggs f) (m : FiberwiseKahlerMetric f)
    (K : RealFieldBundle f) : Prop :=
  (∀ s : S.carrier, K.space s ⊆ infinitesimalAut (f.fiber s) (m.form s)) ∧
  (∀ s : S.carrier, TotallyReal (f.fiber s) (K.space s)) ∧
  SmoothInComplexification K θ

/-- The chosen K is precisely a witness of the imported adaptedness
predicate. Aut-finiteness is a separate condition in Definition 5.5. -/
theorem thetaAdapted_iff (θ : RelativeHiggs f) (m : FiberwiseKahlerMetric f) :
    (metricPredicates f m).thetaAdapted θ ↔
      ∃ K : RealFieldBundle f, AdaptedWith θ m K := Iff.rfl

private theorem splitSum (Y : ComplexManifold.{u}) {n : ℕ}
    (V : Fin n → FiberField Y) (c : Fin n → ℂ) :
    (∑ j : Fin n, c j • V j) =
      realSum Y V (fun j => (c j).re) +
        Complex.I • realSum Y V (fun j => (c j).im) := by
  unfold realSum
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]

private theorem frameSum_mem (Y : ComplexManifold.{u}) {n : ℕ}
    {A : Set (FiberField Y)} {V : Fin n → FiberField Y}
    (hV : RealFrame Y A V) (r : Fin n → ℝ) : realSum Y V r ∈ A := by
  rw [← hV.2]
  exact ⟨r, rfl⟩

/-- Local expansions of smooth complexified (1,0)-forms. Each covector
is defined only on its patch, and its coordinate evaluations have smooth
representatives on intersections with base charts. -/
def LocalExpansion (K : RealFieldBundle f)
    (t : (s : S.carrier) → TangentSpace 𝓘(ℂ, S.model) s →ₗ[ℂ]
      FiberField (f.fiber s)) : Prop :=
  ∀ i : S.carrier, ∃ a : Fin (K.rank i) → (s : S.carrier) → s ∈ K.patch i →
      TangentSpace 𝓘(ℂ, S.model) s →ₗ[ℂ] ℂ,
    (∀ (j : Fin (K.rank i)) (p : S.carrier) (u : S.model),
      ∃ g : S.carrier → ℂ,
        SmoothBase S (K.patch i ∩ (chartAt S.model p).source) g ∧
        ∀ (s : S.carrier) (hs : s ∈ K.patch i),
          s ∈ (chartAt S.model p).source →
            g s = a j s hs (baseVector S p s u)) ∧
    ∀ (s : S.carrier) (hs : s ∈ K.patch i) (v : TangentSpace 𝓘(ℂ, S.model) s),
      t s v = ∑ j : Fin (K.rank i), (a j s hs v) • K.frame i j s hs

/-- Equivalence with imported smoothness. Splitting coefficients proves
complexification membership. The zero extension imposes no smoothness
condition outside the patch. -/
theorem smoothInComplexification_iff_local (K : RealFieldBundle f)
    (θ : RelativeHiggs f) :
    SmoothInComplexification K θ ↔ LocalExpansion K θ.value := by
  classical
  constructor
  · intro h i
    rcases h.2 i with ⟨a, ha, he⟩
    refine ⟨fun j s _ => a j s, ?_, ?_⟩
    · intro j p u
      exact ⟨fun s => a j s (baseVector S p s u), ha j p u, fun _ _ _ => rfl⟩
    · intro s hs v
      exact he s hs v
  · intro h
    constructor
    · intro s v
      rcases h s with ⟨a, _, he⟩
      let V : Fin (K.rank s) → FiberField (f.fiber s) :=
        fun j => K.frame s j s (K.covers s)
      let c : Fin (K.rank s) → ℂ := fun j => a j s (K.covers s) v
      have hV : RealFrame (f.fiber s) (K.space s) V := K.basis s s (K.covers s)
      have hx : θ.value s v = ∑ j : Fin (K.rank s), c j • V j := he s (K.covers s) v
      exact ⟨realSum (f.fiber s) V (fun j => (c j).re),
        frameSum_mem (f.fiber s) hV (fun j => (c j).re),
        realSum (f.fiber s) V (fun j => (c j).im),
        frameSum_mem (f.fiber s) hV (fun j => (c j).im),
        hx.trans (splitSum (f.fiber s) V c)⟩
    · intro i
      rcases h i with ⟨a, ha, he⟩
      let b : Fin (K.rank i) → ScalarForm S := fun j s =>
        if hs : s ∈ K.patch i then a j s hs else 0
      have hb (j : Fin (K.rank i)) (s : S.carrier) (hs : s ∈ K.patch i) :
          b j s = a j s hs := by
        simp only [b, dif_pos hs]
      refine ⟨b, ?_, ?_⟩
      · intro j p u
        rcases ha j p u with ⟨g, hg, heq⟩
        letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
        have hg' : ContMDiffOn 𝓘(ℝ, S.model) 𝓘(ℝ, ℂ) ∞ g
            (K.patch i ∩ (chartAt S.model p).source) := hg
        have eq : Set.EqOn (fun s => b j s (baseVector S p s u)) g
            (K.patch i ∩ (chartAt S.model p).source) := by
          intro s hs
          change b j s (baseVector S p s u) = g s
          rw [hb j s hs.1]
          exact (heq s hs.1 hs.2).symm
        exact hg'.congr eq
      · intro s hs v
        rw [he s hs v]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hb j s hs]

/-- A two-way characterization of all inputs for a fixed family and
chosen real field bundle. The chart equalities above identify the
joint smoothness, holomorphicity and metric conditions. No Higgs
integrability equation is imposed on this almost Higgs field. -/
theorem geometricInputs_iff (K : RealFieldBundle f)
    (t : (s : S.carrier) → TangentSpace 𝓘(ℂ, S.model) s →ₗ[ℂ]
      FiberField (f.fiber s))
    (g : (s : S.carrier) → SuspendedMetric.Tensor (f.fiber s)) :
    (∃ θ : RelativeHiggs f, ∃ m : FiberwiseKahlerMetric f,
      θ.value = t ∧ m.form = g ∧ AdaptedWith θ m K) ↔
    (∀ (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s)
        (p : (f.fiber s).carrier),
      DifferentiableOn ℂ (fieldInChart (f.fiber s) p (t s v))
        (chartAt (f.fiber s).model p).target) ∧
    (∀ (p : S.carrier) (u : S.model),
      SmoothVertical f (chartAt S.model p).source
        (fun s _ => t s (baseVector S p s u))) ∧
    (∀ s : S.carrier, SuspendedMetric.Kahler (f.fiber s) (g s)) ∧
    (∀ (i : S.carrier) (p : f.typical.carrier) (a b : f.typical.model),
      SmoothCoordinate S f.typical (f.patch i) p (E := ℂ) (fun s hs z =>
        let e := f.trivialize i s hs
        (g s).eval (fiberPoint (f.fiber s) f.typical e p z,
          toFiber (f.fiber s) f.typical e p z a,
          toFiber (f.fiber s) f.typical e p z b))) ∧
    (∀ s : S.carrier, K.space s ⊆ infinitesimalAut (f.fiber s) (g s)) ∧
    (∀ s : S.carrier,
      K.space s ∩ Set.image (fun V : FiberField (f.fiber s) => Complex.I • V)
        (K.space s) = ({0} : Set (FiberField (f.fiber s)))) ∧
    LocalExpansion K t := by
  constructor
  · rintro ⟨θ, m, ht, hg, h⟩
    subst t
    subst g
    exact ⟨θ.holomorphic, θ.smooth, m.kahler, m.smooth, h.1, h.2.1,
      (smoothInComplexification_iff_local K θ).mp h.2.2⟩
  · rintro ⟨ho, hs, hk, hm, ha, hr, hl⟩
    let θ : RelativeHiggs f := ⟨t, ho, hs⟩
    let m : FiberwiseKahlerMetric f := ⟨g, hk, hm⟩
    refine ⟨θ, m, rfl, rfl, ?_⟩
    exact ⟨ha, hr, (smoothInComplexification_iff_local K θ).mpr hl⟩

/-- The internal complexification in the actual space of fiber fields. -/
abbrev ComplexFiber (K : RealFieldBundle f) (s : S.carrier) :=
  {x : FiberField (f.fiber s) // x ∈ complexification (f.fiber s) (K.space s)}

private theorem real_neg_mem (K : RealFieldBundle f) (s : S.carrier)
    {a : FiberField (f.fiber s)} (ha : a ∈ K.space s) : -a ∈ K.space s := by
  have h0 : (0 : FiberField (f.fiber s)) ∈ K.space s := by
    simpa only [sub_self] using fieldBundle_sub_mem K s ha ha
  simpa only [zero_sub] using fieldBundle_sub_mem K s h0 ha

private theorem complex_neg_mem (K : RealFieldBundle f) (s : S.carrier)
    (x : ComplexFiber K s) :
    -x.val ∈ complexification (f.fiber s) (K.space s) := by
  rcases x.property with ⟨a, ha, b, hb, hx⟩
  refine ⟨-a, real_neg_mem K s ha, -b, real_neg_mem K s hb, ?_⟩
  rw [hx, smul_neg]
  abel

/-- Reflection in the real summand, expressed on the set-valued real
fibers of Definition 5.5. The imported decomposition_unique establishes
independence of the presentation. -/
private theorem existsFiberImage (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s)) (x : ComplexFiber K s) :
    ∃ y : ComplexFiber K s, ∀ a b : FiberField (f.fiber s),
      a ∈ K.space s → b ∈ K.space s →
      x.val = a + Complex.I • b → y.val = a + Complex.I • (-b) := by
  rcases x.property with ⟨a, ha, b, hb, hx⟩
  refine ⟨⟨a + Complex.I • (-b), ⟨a, ha, -b, real_neg_mem K s hb, rfl⟩⟩, ?_⟩
  intro c d hc hd hy
  have h : a = c ∧ b = d :=
    decomposition_unique (K := K) (s := s) (ht := ht)
      (A := a) (B := b) (C := c) (D := d)
      (ha := ha) (hb := hb) (hc := hc) (hd := hd) (he := hx.symm.trans hy)
  change a + Complex.I • (-b) = c + Complex.I • (-d)
  rw [h.1, h.2]

/-- The involution φ_s determined by the real form K_s. -/
def fiberInvolution (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s)) (x : ComplexFiber K s) :
    ComplexFiber K s :=
  Classical.choose (existsFiberImage K s ht x)

theorem fiberInvolution_apply (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s)) (x : ComplexFiber K s)
    {a b : FiberField (f.fiber s)} (ha : a ∈ K.space s) (hb : b ∈ K.space s)
    (hx : x.val = a + Complex.I • b) :
    (fiberInvolution K s ht x).val = a + Complex.I • (-b) :=
  Classical.choose_spec (existsFiberImage K s ht x) a b ha hb hx

theorem fiberInvolution_involutive (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s)) :
    Function.Involutive (fiberInvolution K s ht) := by
  intro x
  rcases x.property with ⟨a, ha, b, hb, hx⟩
  have hy := fiberInvolution_apply K s ht x ha hb hx
  have hz := fiberInvolution_apply K s ht (fiberInvolution K s ht x)
    ha (real_neg_mem K s hb) hy
  apply Subtype.ext
  rw [hz, neg_neg]
  exact hx.symm

/-- In every real frame the intrinsic involution conjugates coefficients. -/
theorem involutionFrame (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s)) (x : ComplexFiber K s)
    {n : ℕ} (V : Fin n → FiberField (f.fiber s))
    (hV : RealFrame (f.fiber s) (K.space s) V) (c : Fin n → ℂ)
    (hx : x.val = ∑ j : Fin n, c j • V j) :
    (fiberInvolution K s ht x).val =
      ∑ j : Fin n, starRingEnd ℂ (c j) • V j := by
  have hm := frameSum_mem (f.fiber s) hV
  have he := fiberInvolution_apply K s ht x
    (hm (fun j => (c j).re)) (hm (fun j => (c j).im))
    (hx.trans (splitSum (f.fiber s) V c))
  rw [he, splitSum (f.fiber s) V (fun j => starRingEnd ℂ (c j))]
  simp only [realSum, Complex.conj_re, Complex.conj_im, Complex.ofReal_neg,
    neg_smul, Finset.sum_neg_distrib]

/-- Complex-linear covectors on the conjugate tangent space are represented
by conjugate-linear covectors on the original tangent space. -/
abbrev AntiScalarForm (B : ComplexManifold.{u}) :=
  (s : B.carrier) → TangentSpace 𝓘(ℂ, B.model) s →ₛₗ[starRingEnd ℂ] ℂ

/-- Smooth (0,1)-coefficients in the same real frames and base coordinate
vectors used for the imported (1,0)-form predicate. -/
def SmoothCoefficients01 (K : RealFieldBundle f)
    (w : (s : S.carrier) → TangentSpace 𝓘(ℂ, S.model) s → FiberField (f.fiber s)) :
    Prop :=
  ∀ i : S.carrier, ∃ a : Fin (K.rank i) → AntiScalarForm S,
    (∀ (j : Fin (K.rank i)) (p : S.carrier) (u : S.model),
      SmoothBase S (K.patch i ∩ (chartAt S.model p).source)
        (fun s => a j s (baseVector S p s u))) ∧
    ∀ (s : S.carrier) (hs : s ∈ K.patch i) (v : TangentSpace 𝓘(ℂ, S.model) s),
      w s v = ∑ j : Fin (K.rank i), (a j s v) • K.frame i j s hs

/-- A smooth element of A^{0,1}(S,K^ℂ). The argument v of value
represents its conjugate direction in the conjugate tangent space. -/
structure Form01 (K : RealFieldBundle f) where
  value : ∀ s : S.carrier,
    TangentSpace 𝓘(ℂ, S.model) s →ₛₗ[starRingEnd ℂ] FiberField (f.fiber s)
  mem : ∀ s v, value s v ∈ complexification (f.fiber s) (K.space s)
  smooth : SmoothCoefficients01 K (fun s v => value s v)

private def minusConj : ℂ →L[ℝ] ℂ where
  toFun z := -(starRingEnd ℂ z)
  map_add' z w := by
    rw [map_add]
    abel
  map_smul' r z := by
    change -(starRingEnd ℂ (r • z)) = r • (-(starRingEnd ℂ z))
    have hr : starRingEnd ℂ (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
      Complex.conj_ofReal r
    simp only [Algebra.smul_def, map_mul, hr, mul_neg]
  cont := (continuous_star : Continuous (star : ℂ → ℂ)).neg

private theorem smooth_minusConj {U : Set S.carrier} {a : S.carrier → ℂ}
    (ha : SmoothBase S U a) : SmoothBase S U (fun s => minusConj (a s)) := by
  let inst : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  have hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ minusConj Set.univ :=
    ContinuousLinearMap.contMDiffOn minusConj
  have ha' : ContMDiffOn 𝓘(ℝ, S.model) 𝓘(ℝ, ℂ) ∞ a U := ha
  have hm : Set.MapsTo a U Set.univ := by
    intro s _
    exact Set.mem_univ _
  exact hu.comp ha' hm

private def conjugateCoefficient (a : ScalarForm S) : AntiScalarForm S :=
  fun s =>
    { toFun := fun v => minusConj (a s v)
      map_add' := by
        intro v w
        simp only [map_add]
      map_smul' := by
        intro z v
        change -(starRingEnd ℂ (a s (z • v))) =
          starRingEnd ℂ z • (-(starRingEnd ℂ (a s v)))
        simp only [map_smul, smul_eq_mul, map_mul, mul_neg] }

private def conjugateValue (θ : RelativeHiggs f) (m : FiberwiseKahlerMetric f)
    (K : RealFieldBundle f) (h : AdaptedWith θ m K) (s : S.carrier)
    (v : TangentSpace 𝓘(ℂ, S.model) s) : FiberField (f.fiber s) :=
  -(fiberInvolution K s (h.2.1 s) ⟨θ.value s v, h.2.2.1 s v⟩).val

/-- The intrinsic pointwise formula has the negative complex conjugates
of the smooth coefficients of θ on every patch. Uniqueness of the real
and imaginary parts gives the same value on overlapping patches. -/
private theorem conjugateExpansion (θ : RelativeHiggs f) (m : FiberwiseKahlerMetric f)
    (K : RealFieldBundle f) (h : AdaptedWith θ m K) :
    SmoothCoefficients01 K (conjugateValue θ m K h) := by
  intro i
  rcases h.2.2.2 i with ⟨a, ha, he⟩
  refine ⟨fun j => conjugateCoefficient (S := S) (a j), ?_, ?_⟩
  · intro j p u
    exact smooth_minusConj (S := S) (ha j p u)
  · intro s hs v
    let x : ComplexFiber K s := ⟨θ.value s v, h.2.2.1 s v⟩
    let V : Fin (K.rank i) → FiberField (f.fiber s) := fun j => K.frame i j s hs
    let c : Fin (K.rank i) → ℂ := fun j => a j s v
    have hx : x.val = ∑ j : Fin (K.rank i), c j • V j := he s hs v
    change -(fiberInvolution K s (h.2.1 s) x).val =
      ∑ j : Fin (K.rank i), (-(starRingEnd ℂ (c j))) • V j
    rw [involutionFrame K s (h.2.1 s) x V (K.basis i s hs) c hx]
    simp only [neg_smul, Finset.sum_neg_distrib]

/-- Li–Sheng, Definition 5.6 (def:comp_conj_higgs). For the chosen
adapted fiberwise Kähler metric and real bundle, the conjugate Higgs
field sends v̄ to −φ_s(θ_s(v)). The real-frame computation proves
conjugate linearity and smoothness in the base.

This constructs the conjugate used by the Simpson mechanism. The later
parent Theorem 1.16 (= 6.32) still requires the geometry of arbitrary
curve families, the moduli spaces and the nonabelian Hodge comparison. -/
def conjugateHiggsForm (θ : RelativeHiggs f) (m : FiberwiseKahlerMetric f)
    (K : RealFieldBundle f) (h : AdaptedWith θ m K) : Form01 K where
  value s :=
    { toFun := conjugateValue θ m K h s
      map_add' := by
        intro v w
        rcases conjugateExpansion θ m K h s with ⟨a, _, he⟩
        rw [he s (K.covers s) (v + w), he s (K.covers s) v, he s (K.covers s) w]
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro z v
        rcases conjugateExpansion θ m K h s with ⟨a, _, he⟩
        rw [he s (K.covers s) (z • v), he s (K.covers s) v]
        simp only [map_smulₛₗ, smul_eq_mul, Finset.smul_sum, smul_smul] }
  mem s v := complex_neg_mem K s
    (fiberInvolution K s (h.2.1 s) ⟨θ.value s v, h.2.2.1 s v⟩)
  smooth := conjugateExpansion θ m K h

/-- The defining pointwise formula, with the paper's minus sign. -/
theorem conjugateHiggsForm_apply (θ : RelativeHiggs f)
    (m : FiberwiseKahlerMetric f) (K : RealFieldBundle f)
    (h : AdaptedWith θ m K) (s : S.carrier)
    (v : TangentSpace 𝓘(ℂ, S.model) s) :
    (conjugateHiggsForm θ m K h).value s v =
      -(fiberInvolution K s (h.2.1 s) ⟨θ.value s v, h.2.2.1 s v⟩).val := rfl

/-- For θ_s(v) = a + ib the conjugate value is −a + ib. -/
theorem conjugateHiggsForm_split (θ : RelativeHiggs f)
    (m : FiberwiseKahlerMetric f) (K : RealFieldBundle f)
    (h : AdaptedWith θ m K) (s : S.carrier)
    (v : TangentSpace 𝓘(ℂ, S.model) s) {a b : FiberField (f.fiber s)}
    (ha : a ∈ K.space s) (hb : b ∈ K.space s)
    (hv : θ.value s v = a + Complex.I • b) :
    (conjugateHiggsForm θ m K h).value s v = -a + Complex.I • b := by
  rw [conjugateHiggsForm_apply]
  have hp := fiberInvolution_apply K s (h.2.1 s)
    ⟨θ.value s v, h.2.2.1 s v⟩ ha hb hv
  rw [hp, smul_neg]
  abel

private theorem formValue_injective (K : RealFieldBundle f) :
    Function.Injective (fun w : Form01 K => w.value) := by
  rintro ⟨a, ha, sa⟩ ⟨b, hb, sb⟩ he
  change a = b at he
  subst b
  rfl

/-- The pointwise formula uniquely characterizes the smooth form. Both
real components belong to the chosen bundle of holomorphic infinitesimal
metric automorphisms. -/
theorem eq_conjugateHiggsForm_iff (θ : RelativeHiggs f)
    (m : FiberwiseKahlerMetric f) (K : RealFieldBundle f)
    (h : AdaptedWith θ m K) (w : Form01 K) :
    w = conjugateHiggsForm θ m K h ↔
      ∀ (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s),
        ∃ a ∈ K.space s, ∃ b ∈ K.space s,
          a ∈ infinitesimalAut (f.fiber s) (m.form s) ∧
          b ∈ infinitesimalAut (f.fiber s) (m.form s) ∧
          θ.value s v = a + Complex.I • b ∧
          w.value s v = -a + Complex.I • b := by
  constructor
  · intro hw s v
    rcases h.2.2.1 s v with ⟨a, ha, b, hb, hv⟩
    rw [hw]
    exact ⟨a, ha, b, hb, h.1 s ha, h.1 s hb, hv,
      conjugateHiggsForm_split θ m K h s v ha hb hv⟩
  · intro hw
    apply formValue_injective K
    funext s
    apply LinearMap.ext
    intro v
    rcases hw s v with ⟨a, ha, b, hb, _, _, hv, he⟩
    exact he.trans (conjugateHiggsForm_split θ m K h s v ha hb hv).symm

end NzLean.NonlinearHarmonicMetrics.Definition56

end
