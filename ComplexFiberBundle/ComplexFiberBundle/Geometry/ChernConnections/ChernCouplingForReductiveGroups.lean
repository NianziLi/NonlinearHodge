import Mathlib.Tactic.Abel
import Mathlib.Topology.Connected.Basic
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberwiseKahlerReduction
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
import ComplexFiberBundle.Geometry.ChernConnections.DescendedCurvatureFormula
import ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne
import ComplexFiberBundle.Geometry.ChernConnections.CouplingInReductionFrames

namespace NzLean.RelativelyKahlerFibrations.Proposition424

open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open Atlas420 KahlerReduction421 Lemma426
open DescendedCurvatureFormula ChernCouplingTypeOneOne CouplingInReductionFrames

private theorem expandCouplingSigns (r a b c d : ℝ) :
    r - ((a + b) - (c + d)) = r - b + d - (a - c) := by
  abel

/- Source: Associated relatively Kähler bundles, Proposition 4.24,
   prop:induced_rel_kahler, line 1767, with the group hypotheses in
   the paragraph preceding Lemma 4.21 and its following remark.

   We use the Lie-group description of a complex reductive group with
   specified compact real form. K is maximal compact, meets every
   connected component of G, and the differential of its inclusion
   identifies Lie G with Lie K ⊕ i Lie K. The global conditions retain
   the paper's domain even though the coupling calculation itself uses
   only compactness and the infinitesimal splitting.

   B and πG describe the smooth and holomorphic principal bundle P.
   The subset R with atlas π is P_K. The connections C and A are the
   Chern connection and its restriction A_K. The two quotient atlases
   q and Q present the same associated bundle X.

   The step remaining after Hamiltonian descent is to establish complex
   type and the Lemma 4.21 fiber restriction for the same descended
   form. We also give the exterior derivative and curvature formulas,
   with the alternating Kähler convention ω(v,Iv) > 0 for v ≠ 0. -/
theorem chernCouplingForReductiveGroup
    {D E U L T W G S P X : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [TopologicalSpace S] [ChartedSpace E S]
    [TopologicalSpace P] [ChartedSpace U P]
    [TopologicalSpace X] [ChartedSpace W X]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℂ,D) ∞ G]
    [IsManifold 𝓘(ℝ,E) ∞ S] [IsManifold 𝓘(ℂ,E) ∞ S]
    [IsManifold 𝓘(ℝ,U) ∞ P] [IsManifold 𝓘(ℂ,U) ∞ P]
    [IsManifold 𝓘(ℝ,W) ∞ X] [IsManifold 𝓘(ℂ,W) ∞ X]
    (B : Atlas420.Principal D E U G S P)
    (Y : ComplexManifold.{0}) [MulAction G Y.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier]
    [IsManifold 𝓘(ℂ,Y.model) ∞ Y.carrier]
    (a : Atlas420.ByAutomorphisms D G Y)
    (holG : ContMDiff ((𝓘(ℂ,D)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,Y.model) ∞
      (fun z : G × Y.carrier => z.1 • z.2))
    (ωY : Y.carrier → Form Y.model)
    (hY : Atlas420.Kahler Y (modelEvaluation Y ωY))
    (hω : SmoothClosed ωY)
    (type11 : ∀ (y : Y.carrier) (u v : Y.model),
      ωY y (Complex.I • u) (Complex.I • v) = ωY y u v)
    (positive : ∀ (y : Y.carrier) (u : Y.model),
      u ≠ 0 → 0 < ωY y u (Complex.I • u))
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (_maximalCompact : ∀ H : Subgroup G,
      K ≤ H → IsCompact (H : Set G) → H ≤ K)
    (_meetsComponents : ∀ g : G, ∃ k : ↥K, k.val ∈ connectedComponent g)
    (pres : K ≤ KahlerReduction421.isometries Y a (modelEvaluation Y ωY))
    (R : Set P) (r : KahlerReduction421.Reduction B K R)
    [ChartedSpace L ↥K] [ChartedSpace T ↥R]
    [LieGroup 𝓘(ℝ,L) ∞ ↥K]
    [IsManifold 𝓘(ℝ,T) ∞ ↥R]
    (hκ : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,D) ∞ (fun k : ↥K => k.val))
    (realForm : Function.Bijective (fun b : L × L =>
      tangentD ℝ L D (fun k : ↥K => k.val) 1 b.1 +
        Complex.I • tangentD ℝ L D (fun k : ↥K => k.val) 1 b.2))
    (hi : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ (fun p : ↥R => p.val))
    (πG : PrincipalAtlas ℂ E D U S G P)
    (compatG : ∀ p : P, πG.proj p = B.base p ∧
      ∀ g : G, πG.act (p,g) = B.right p g)
    (π : PrincipalAtlas ℝ E L T S ↥K ↥R)
    (compat : ∀ p : ↥R, π.proj p = B.base p.val ∧
      ∀ k : ↥K, (π.act (p,k)).val = B.right p.val k.val)
    (C : PrincipalConnection πG) (A : PrincipalConnection π)
    (restrictForm : ∀ (p : ↥R) (v : T),
      tangentD ℝ L D (fun k : ↥K => k.val) 1 (A.form p v) =
        C.form p.val (tangentD ℝ T U (fun t : ↥R => t.val) p v))
    (actSmooth : ContMDiff ((𝓘(ℝ,Y.model)).prod (𝓘(ℝ,L)))
      𝓘(ℝ,Y.model) ∞
      (fun z : Y.carrier × ↥K => actionOnY Y K (z.2⁻¹) z.1))
    (preserves : ∀ (k : ↥K) (y : Y.carrier) (u v : Y.model),
      ωY (actionOnY Y K k y)
        (tangentD ℝ Y.model Y.model (actionOnY Y K k) y u)
        (tangentD ℝ Y.model Y.model (actionOnY Y K k) y v) = ωY y u v)
    (μ : Y.carrier → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (equivariant : ∀ (k : ↥K) (y : Y.carrier) (ξ : L),
      μ (actionOnY Y K (k⁻¹) y)
        (tangentD ℝ L L (fun h : ↥K => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (moment : ∀ (y : Y.carrier) (ξ : L) (v : Y.model),
      tangentD ℝ Y.model ℝ (fun z => μ z ξ) y v =
        -(ωY y (tangentD ℝ L Y.model
          (fun k : ↥K => actionOnY Y K (k⁻¹) y) 1 ξ) v)) :
    letI : ChartedSpace (T × Y.model) (↥R × Y.carrier) :=
      prodChartedSpace T ↥R Y.model Y.carrier
    letI : ChartedSpace (U × Y.model) (P × Y.carrier) :=
      prodChartedSpace U P Y.model Y.carrier
    ∀ (q : PrincipalAtlas ℝ W L (T × Y.model) X ↥K (↥R × Y.carrier))
      (Q : PrincipalAtlas ℂ W D (U × Y.model) X G (P × Y.carrier)),
      (∀ (z : ↥R × Y.carrier) (k : ↥K),
        q.act (z,k) = (π.act (z.1,k), actionOnY Y K (k⁻¹) z.2)) →
      (∀ (z : P × Y.carrier) (g : G),
        Q.act (z,g) = (πG.act (z.1,g), g⁻¹ • z.2)) →
      (∀ (p : ↥R) (y : Y.carrier), q.proj (p,y) = Q.proj (p.val,y)) →
      let ωXS := KahlerReduction421.induced B Y a (modelEvaluation Y ωY) pres r
      ∃ θ : X → Form W,
        SmoothClosed θ ∧
        (∀ (x : X) (v w : W),
          θ x (Complex.I • v) (Complex.I • w) = θ x v w) ∧
        (∀ (p : ↥R) (y : Y.carrier) (u v : T × Y.model),
          θ (q.proj (p,y)) (tangentD ℝ (T × Y.model) W q.proj (p,y) u)
            (tangentD ℝ (T × Y.model) W q.proj (p,y) v) =
          ωY y u.2 v.2 - productExterior
            (fun (z : ↥R × Y.carrier) (b : T × Y.model) =>
              μ z.2 (A.form z.1 b.1)) p y u v) ∧
        (∀ (p : ↥R) (y : Y.carrier) (v w : T) (u z : Y.model),
          let ψ : T → ↥R := (chartAt T p).symm
          let χ : Y.model → Y.carrier := (chartAt Y.model y).symm
          let Dμ := fun (b : Y.model) (ξ : L) =>
            fderiv ℝ (fun t : Y.model => μ (χ t) ξ) ((chartAt Y.model y) y) b
          let Dα := fun (b c : T) =>
            fderiv ℝ (fun t : T => μ y (A.form (ψ t) (tangentD ℝ T T ψ t c)))
              ((chartAt T p) p) b
          θ (q.proj (p,y))
            (tangentD ℝ (T × Y.model) W q.proj (p,y) (v,u))
            (tangentD ℝ (T × Y.model) W q.proj (p,y) (w,z)) =
          ωY y u z - Dμ u (A.form p w) + Dμ z (A.form p v) -
            (Dα v w - Dα w v)) ∧
        (∀ (p : ↥R) (y : Y.carrier) (v w : T) (u z : Y.model),
          θ (q.proj (p,y))
            (tangentD ℝ (T × Y.model) W q.proj (p,y) (v,u))
            (tangentD ℝ (T × Y.model) W q.proj (p,y) (w,z)) =
          ωY y (u - tangentD ℝ L Y.model
              (fun k : ↥K => actionOnY Y K (k⁻¹) y) 1 (A.form p v))
            (z - tangentD ℝ L Y.model
              (fun k : ↥K => actionOnY Y K (k⁻¹) y) 1 (A.form p w)) -
          μ y (horizontalCurvature A p v w)) ∧
        Atlas420.SmoothFiberKahler B Y ωXS ∧
        Atlas420.Modeled B Y (modelEvaluation Y ωY) ωXS ∧
        (∀ (s : S) (p : ↥R), π.proj p = s →
          framePull T W Y q.proj θ p = modelEvaluation Y ωY ∧
          framePull T W Y q.proj θ p = Atlas420.pull B Y ωXS p.val ∧
          Atlas420.Kahler Y (framePull T W Y q.proj θ p) ∧
          (∀ y : Y.carrier,
            let d := fun u : Y.model =>
              mfderiv 𝓘(ℝ,T × Y.model) 𝓘(ℝ,W) q.proj (p,y)
                ((0,u) : T × Y.model)
            (∀ u v : Y.model,
              θ (q.proj (p,y)) (d u) (d v) = ωY y u v ∧
              θ (q.proj (p,y)) (d u) (d v) =
                Atlas420.pull B Y ωXS p.val ⟨y,u,v⟩) ∧
            ∀ u : Y.model, u ≠ 0 →
              0 < θ (q.proj (p,y)) (d u) (d (Complex.I • u))) ∧
          ∀ (b : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model b).target →
            let e := (chartAt Y.model b).symm
            let j := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e z
            let c := Atlas420.coefficient Y (framePull T W Y q.proj θ p) b z
            (∀ u v : Y.model, c u v = ωY (e z) (j u) (j v)) ∧
            (∀ u v : Y.model, c u v = -c v u) ∧
            (∀ u v : Y.model, c (Complex.I • u) (Complex.I • v) = c u v) ∧
            ∀ u : Y.model, u ≠ 0 → 0 < c u (Complex.I • u)) ∧
        (∀ w : Atlas420.VerticalPairs B Y → ℝ,
          (∀ (s : S) (p : ↥R), π.proj p = s →
            Atlas420.pull B Y w p.val = framePull T W Y q.proj θ p) ↔ w = ωXS) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  letI : ChartedSpace (T × Y.model) (↥R × Y.carrier) :=
    prodChartedSpace T ↥R Y.model Y.carrier
  letI : ChartedSpace (U × Y.model) (P × Y.carrier) :=
    prodChartedSpace U P Y.model Y.carrier
  refine fun q Q diagonal diagG same => ?_
  have actHol (k : ↥K) : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (actionOnY Y K k) := a.2 k.val
  have kinj : Function.Injective K.subtype := by
    intro k l h
    exact Subtype.ext h
  have rinj : Function.Injective (fun p : ↥R => p.val) := by
    intro p t h
    exact Subtype.ext h
  have over (p : ↥R) : πG.proj p.val = π.proj p :=
    (compatG p.val).1.trans (compat p).1.symm
  have iequiv (p : ↥R) (k : ↥K) :
      (π.act (p,k)).val = πG.act (p.val,k.val) :=
    ((compat p).2 k).trans ((compatG p.val).2 k.val).symm
  -- Construct the closed basic coupling form on P_K × Y and descend
  -- it along q, retaining the horizontal curvature identity.
  have desc := descended_curvature_formula (V := Y.model) (W := W) (X := X)
    A (actionOnY Y K)
    (fun y => one_smul G y)
    (fun k l y => mul_smul (k : G) (l : G) y)
    actSmooth actHol ωY hω type11 positive preserves
    μ hμ equivariant moment q diagonal
  let θ : X → Form W := Classical.choose desc
  have spec := Classical.choose_spec desc
  have hpull : ∀ (p : ↥R) (y : Y.carrier) (u v : T × Y.model),
      θ (q.proj (p,y)) (tangentD ℝ (T × Y.model) W q.proj (p,y) u)
        (tangentD ℝ (T × Y.model) W q.proj (p,y) v) =
          symplecticCoupling A.form μ ωY p y u v := spec.2.1
  -- Chern compatibility gives complex type (1,1) for this descent.
  have h11 := chern_coupling_type_one_one
    (π := π) (πG := πG) (V := Y.model) (W := W)
    (Y := Y.carrier) (X := X)
    (η := ωY) (hη := hω) (type11 := type11) (positive := positive)
    (μ := μ) (hμ := hμ)
    K.subtype kinj hκ realForm
    (fun p : ↥R => p.val) rinj hi over iequiv C A restrictForm
    (fun (g : G) (y : Y.carrier) => g • y)
    (fun y => one_smul G y) (fun g h y => mul_smul g h y)
    holG actSmooth preserves equivariant moment q Q diagonal diagG same
    θ spec.1 hpull
  -- Recover the actual fiberwise metric defined by Lemma 4.21.
  have metric := (KahlerReduction421.fiberwiseKahlerReduction
    B Y a (modelEvaluation Y ωY) hY K hK pres).1 R r
  have frames := coupling_in_reduction_frames
    (L := L) (T := T) (W := W) (X := X)
    B Y a ωY hY K hK pres R r π compat A actSmooth actHol
    hω type11 positive preserves μ hμ equivariant moment q diagonal
  refine ⟨θ, spec.1, h11, hpull, ?_, spec.2.2.2,
    metric.2.1, metric.2.2.1, ?_, frames.2⟩
  · -- Expand d⟨μ,A_K⟩ in the two product directions.
    intro p y v w u z
    refine (hpull p y (v,u) (w,z)).trans ?_
    dsimp only [symplecticCoupling, productExterior, productVariation,
      coefficientDerivative]
    exact expandCouplingSigns _ _ _ _ _
  · intro s p hs
    have hp := frames.1 s p hs
    have heq : framePull T W Y q.proj θ p = modelEvaluation Y ωY := hp.1
    have hred := heq.trans (metric.1 p.val p.property).symm
    refine ⟨heq, hred, ?_, ?_, ?_⟩
    · rw [heq]
      exact hY
    · -- For φ_p = q ∘ i_p the differential of i_p sends u to (0,u).
      -- Evaluate both pullback identities on the actual tangent pair.
      intro y
      constructor
      · intro u v
        exact ⟨congrFun heq (⟨y,u,v⟩ : Atlas420.Directions Y),
          congrFun hred (⟨y,u,v⟩ : Atlas420.Directions Y)⟩
      · intro u hu
        change 0 < framePull T W Y q.proj θ p ⟨y,u,Complex.I • u⟩
        rw [heq]
        exact positive y u hu
    · -- The inverse-chart differentials give the fiber coefficients.
      -- Alternation, complex invariance and positivity follow from hY.
      intro b z hz
      rw [heq]
      have hc := hY b z hz
      exact ⟨fun _ _ => rfl, hc.2.2.2.1, hc.2.2.2.2.1,
        hc.2.2.2.2.2.1⟩

end NzLean.RelativelyKahlerFibrations.Proposition424
