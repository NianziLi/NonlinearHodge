import ComplexFiberBundle.Geometry.ComplexBundles.SmoothVerticalFactorization
import Mathlib.Tactic.Abel

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open QuotientCoordinates
open VerticalFactorization

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, Definition 2.3 and Lemma 2.4,
   eq:quot_exact_seq near line 434. The product splittings give local
   Dolbeault operators. Their differences define the vertical cocycle
   whose overlap equations characterize existence of a global splitting. -/

universe u v w z t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- A smooth vertical morphism factoring the difference D - E on U. -/
def IsVerticalDifference (U : Set X) (D E : MapFamily P)
    (A : ToVertical P U) : Prop :=
  SmoothToVertical P U A ∧
    ∀ x : U, D x.val - E x.val = (verticalInclusion P x.val).comp (A x)

/-- The smoothness and prescribed projection conditions on an open domain.
The values of the ambient family outside the domain are unrestricted. -/
private def IsDbarOn (U : Set X) (D : MapFamily P) : Prop :=
  (∀ R C : QuotientCoordinates.Patch P, ∀ x ∈ U,
    x ∈ R.dom → x ∈ C.dom →
      JointAt 𝓘(ℝ, B × V) (localMatrix R C D) x) ∧
  ∀ x ∈ U, ∀ u : antiSpace B, baseProjection P x (D x u) = u.val

/-- The coordinate maps used in the smoothness tests are the actual frame
maps and are bijective on the patch. In QuotientFrameBlocks, `frameIn_val`
identifies their values with the frame combinations under `uFrame` and
`kFrame`. The quotient columns retain the vertical and lifted columns,
as expressed by `Patch.classFormula` in VerticalQuotientCharts.

The last three assertions expand the smoothness of these frames through
`inChartD` and `chartD` to the differentials of fixed charts evaluated at
the varying points of the neighborhood. -/
private theorem patchFrameFacts (R : QuotientCoordinates.Patch P) {x : X}
    (hx : x ∈ R.dom) :
    let baseTest (s : S) (v : X → B) : Prop :=
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞
        (fun y : X => (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B)
          (chartAt B s) (P.f y) (v y) : B)) x
    let tangentTest (v : X → B × V) : Prop :=
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
        (fun y : X => (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V)
          (chartAt (B × V) x) y (v y) : B × V)) x
    (Function.Bijective (R.uMap x) ∧ Function.Bijective (R.kMap x) ∧
      Function.Bijective (R.eMap x)) ∧
    R.uMap x = frameIn (antiSpace B) (fun j => R.u j x) ∧
    R.kMap x = frameIn (P.T10 x) (fun i => R.k i x) ∧
    R.eMap x = quotientColumns (P.T10 x) (fun i => R.k i x) (fun j => R.h j x) ∧
    (∀ j, ∃ s : S, P.f x ∈ (chartAt B s).source ∧
      baseTest s (fun y => vr (R.u j y)) ∧ baseTest s (fun y => vi (R.u j y))) ∧
    (∀ i, tangentTest (fun y => vr (R.k i y)) ∧
      tangentTest (fun y => vi (R.k i y))) ∧
    (∀ j, tangentTest (fun y => vr (R.h j y)) ∧
      tangentTest (fun y => vi (R.h j y))) :=
  ⟨⟨R.uBij hx, R.kBij hx, R.eBij hx⟩, rfl, rfl, rfl,
    R.uSmooth x hx, R.kSmooth x hx, R.hSmooth x hx⟩

private theorem productDbarFacts {W : Set S}
    {e : OpenPartialHomeomorph X (S × Y)}
    (he : SmoothTrivialization (B := B) (V := V) P.f W e) :
    IsDbarOn P e.source (Trivialization.productLocalDbar P e) ∧
      ∀ x ∈ e.source, Function.Injective (verticalInclusion P x) := by
  obtain ⟨r, L, hL, _, hs⟩ := Trivialization.localQuotientSplitting P he
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro R C x hx hr hc
    exact (hs R C x hx hr hc).2.2
  · intro x hx u
    -- ProductHorizontalLift complexifies the differential of the inverse
    -- trivialization on horizontal vectors. Its quotient class is D_a(u).
    let d := mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, B × V) e.symm (e x)
    let z : ComplexTangent B V x := vec (d (vr u.val, 0)) (d (vi u.val, 0))
    have hz : Trivialization.h (B := B) (V := V) e x u.val = z := rfl
    have hp := Trivialization.liftRightInverse P he hx u.val
    rw [hz] at hp
    exact (projection_class P x z).trans hp
  · intro x hx k l hkl
    have h := congrArg (fun q : QuotientFiber P x => L x hx q) hkl
    rw [(hL x hx).2.1 k, (hL x hx).2.1 l] at h
    exact congrArg Prod.snd h

/-- On an open set the difference of two local splittings is smooth
and projects to zero, so the smooth vertical factorization applies. -/
private theorem factorDbarDifference (U : Set X) (hU : IsOpen U)
    (D E : MapFamily P) (hD : IsDbarOn P U D) (hE : IsDbarOn P U E) :
    ∃! A : ToVertical P U, IsVerticalDifference P U D E A := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let H : ToQuotient P U := fun x => D x.val - E x.val
  have hH : SmoothToQuotient P U H := by
    intro R C x hx hr hc
    apply jointAt_iff.mpr
    intro v
    have hp : SmoothValueAt 𝓘(ℝ, B × V)
        (fun y => (localMatrix R C D y v, localMatrix R C E y v)) x :=
      smoothPair_iff.mpr
        ⟨jointAt_iff.mp (hD.1 R C x hx hr hc) v,
          jointAt_iff.mp (hE.1 R C x hx hr hc) v⟩
    let T := QuotCoords C.m C.n
    let subMap : (T × T) →ₗ[ℂ] T := LinearMap.fst ℂ T T - LinearMap.snd ℂ T T
    have hs : JointAt 𝓘(ℝ, B × V) (fun _ : X => subMap) x := by
      apply jointAt_iff.mpr
      intro p
      exact contMDiffAt_const
    apply (joint_apply hs hp).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    change decode (C.eMap y) (extendQuotient P U H y (R.uMap y v)) =
      decode (C.eMap y) (D y (R.uMap y v)) -
        decode (C.eMap y) (E y (R.uMap y v))
    simp only [extendQuotient, dif_pos hy, H, LinearMap.sub_apply, map_sub]
  have hz : ∀ x : U, (baseProjection P x.val).comp (H x) = 0 := by
    intro x
    apply LinearMap.ext
    intro u
    change baseProjection P x.val (D x.val u - E x.val u) = 0
    rw [map_sub, hD.2 x.val x.property u, hE.2 x.val x.property u, sub_self]
  exact (smoothVerticalFactorization P U hU H hH).mp hz

/-- A family agreeing with a vertical translate of a local splitting
is itself a local splitting. In quotient coordinates the vertical
inclusion sends a column k to the pair (k, 0). -/
private theorem dbarOnOfCorrection (U : Set X) (hU : IsOpen U)
    (D G : MapFamily P) (hD : IsDbarOn P U D)
    (A : ToVertical P U) (hA : SmoothToVertical P U A)
    (heq : ∀ (y : X) (hy : y ∈ U),
      G y = D y + (verticalInclusion P y).comp (A ⟨y, hy⟩)) :
    IsDbarOn P U G := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  constructor
  · intro R C x hx hr hc
    apply jointAt_iff.mpr
    intro v
    have hp : SmoothValueAt 𝓘(ℝ, B × V)
        (fun y => (localMatrix R C D y v,
          decode (C.kMap y) (extendVertical P U A y (R.uMap y v)))) x :=
      smoothPair_iff.mpr
        ⟨jointAt_iff.mp (hD.1 R C x hx hr hc) v,
          jointAt_iff.mp (hA R C x hx hr hc) v⟩
    let T := QuotCoords C.m C.n
    let addK : (T × Column C.m) →ₗ[ℂ] T :=
      (LinearMap.id : T →ₗ[ℂ] T).coprod
        ((LinearMap.id : Column C.m →ₗ[ℂ] Column C.m).prod
          (0 : Column C.m →ₗ[ℂ] (Column C.n × Column C.n)))
    have hs : JointAt 𝓘(ℝ, B × V) (fun _ : X => addK) x := by
      apply jointAt_iff.mpr
      intro p
      exact contMDiffAt_const
    apply (joint_apply hs hp).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx, C.openDom.mem_nhds hc] with y hy hyc
    change decode (C.eMap y) (G y (R.uMap y v)) =
      decode (C.eMap y) (D y (R.uMap y v)) +
        (decode (C.kMap y) (extendVertical P U A y (R.uMap y v)), 0)
    simp only [extendVertical, dif_pos hy]
    rw [heq y hy, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have hi := C.inclusion_formula hyc
      (decode (C.kMap y) (A ⟨y, hy⟩ (R.uMap y v)))
    have hframes := (patchFrameFacts P C hyc).1
    rw [apply_decode hframes.2.1] at hi
    rw [hi, decode_apply hframes.2.2]
  · intro x hx u
    have hz : baseProjection P x (verticalInclusion P x (A ⟨x, hx⟩ u)) = 0 :=
      DFunLike.congr_fun (projection_inclusion P x) (A ⟨x, hx⟩ u)
    rw [heq x hx, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      hD.2 x hx u, hz, add_zero]

/-- For any covering family of smooth bundle trivializations, the unique
smooth factors of D_b - D_a form a cocycle. A global smooth Dolbeault
splitting exists exactly when this cocycle has the form A_a - A_b.
All overlap equalities are equalities of complex-linear fiber maps. -/
theorem splittingCompatibilityCriterion {ι : Type t} {W : ι → Set S}
    (e : ι → OpenPartialHomeomorph X (S × Y))
    (he : ∀ a : ι, SmoothTrivialization (B := B) (V := V) P.f (W a) (e a))
    (cover : ∀ x : X, ∃ a : ι, x ∈ (e a).source) :
    ∃ c : (a b : ι) → ToVertical P ((e a).source ∩ (e b).source),
      (∀ a b : ι,
        IsVerticalDifference P ((e a).source ∩ (e b).source)
          (Trivialization.productLocalDbar P (e b))
          (Trivialization.productLocalDbar P (e a)) (c a b) ∧
        ∀ d : ToVertical P ((e a).source ∩ (e b).source),
          IsVerticalDifference P ((e a).source ∩ (e b).source)
            (Trivialization.productLocalDbar P (e b))
            (Trivialization.productLocalDbar P (e a)) d → d = c a b) ∧
      (∀ (a b k : ι) (x : X) (ha : x ∈ (e a).source)
          (hb : x ∈ (e b).source) (hk : x ∈ (e k).source),
        c a b ⟨x, ha, hb⟩ + c b k ⟨x, hb, hk⟩ = c a k ⟨x, ha, hk⟩) ∧
      ((∃ D : MapFamily P, SmoothMorphism P D ∧
          ∀ (x : X) (u : antiSpace B), baseProjection P x (D x u) = u.val) ↔
        ∃ A : (a : ι) → ToVertical P (e a).source,
          (∀ a : ι, SmoothToVertical P (e a).source (A a)) ∧
          ∀ (a b : ι) (x : X) (ha : x ∈ (e a).source)
            (hb : x ∈ (e b).source),
            A a ⟨x, ha⟩ - A b ⟨x, hb⟩ = c a b ⟨x, ha, hb⟩) := by
  classical
  let U : ι → Set X := fun a => (e a).source
  let L : ι → MapFamily P := fun a => Trivialization.productLocalDbar P (e a)
  have hL (a : ι) : IsDbarOn P (U a) (L a) ∧
      ∀ x ∈ U a, Function.Injective (verticalInclusion P x) :=
    productDbarFacts P (he a)
  have hex (a b : ι) : ∃! d : ToVertical P (U a ∩ U b),
      IsVerticalDifference P (U a ∩ U b) (L b) (L a) d := by
    apply factorDbarDifference P (U a ∩ U b)
      ((e a).open_source.inter (e b).open_source) (L b) (L a)
    · exact ⟨fun R C x hx => (hL b).1.1 R C x hx.2,
        fun x hx => (hL b).1.2 x hx.2⟩
    · exact ⟨fun R C x hx => (hL a).1.1 R C x hx.1,
        fun x hx => (hL a).1.2 x hx.1⟩
  let c : (a b : ι) → ToVertical P (U a ∩ U b) :=
    fun a b => Classical.choose (hex a b).exists
  have hc (a b : ι) : IsVerticalDifference P (U a ∩ U b) (L b) (L a) (c a b) :=
    Classical.choose_spec (hex a b).exists
  have eqc (a b : ι) (x : X) (ha : x ∈ U a) (hb : x ∈ U b)
      (u : antiSpace B) :
      verticalInclusion P x (c a b ⟨x, ha, hb⟩ u) = L b x u - L a x u :=
    congrArg (fun T : antiSpace B →ₗ[ℂ] QuotientFiber P x => T u)
      ((hc a b).2 ⟨x, ha, hb⟩).symm
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨hc a b, fun d hd => (hex a b).unique hd (hc a b)⟩
  · intro a b k x ha hb hk
    apply LinearMap.ext
    intro u
    apply (hL a).2 x ha
    rw [LinearMap.add_apply, map_add, eqc a b x ha hb u,
      eqc b k x hb hk u, eqc a k x ha hk u]
    abel
  · constructor
    · rintro ⟨D, hD, hproj⟩
      have hdiff (a : ι) : ∃! A : ToVertical P (U a),
          IsVerticalDifference P (U a) D (L a) A :=
        factorDbarDifference P (U a) (e a).open_source D (L a)
          ⟨fun R C x _ => hD R C x, fun x _ => hproj x⟩ (hL a).1
      let A : (a : ι) → ToVertical P (U a) :=
        fun a => Classical.choose (hdiff a).exists
      have hA (a : ι) : IsVerticalDifference P (U a) D (L a) (A a) :=
        Classical.choose_spec (hdiff a).exists
      have eqA (a : ι) (x : X) (ha : x ∈ U a) (u : antiSpace B) :
          verticalInclusion P x (A a ⟨x, ha⟩ u) = D x u - L a x u :=
        congrArg (fun T : antiSpace B →ₗ[ℂ] QuotientFiber P x => T u)
          ((hA a).2 ⟨x, ha⟩).symm
      refine ⟨A, fun a => (hA a).1, ?_⟩
      intro a b x ha hb
      apply LinearMap.ext
      intro u
      apply (hL a).2 x ha
      rw [LinearMap.sub_apply, map_sub, eqA a x ha u, eqA b x hb u,
        eqc a b x ha hb u]
      abel
    · rintro ⟨A, hA, hsub⟩
      -- Choose one corrected representative at each point. The overlap
      -- equations identify it with every other available representative.
      let i : X → ι := fun x => Classical.choose (cover x)
      have hi (x : X) : x ∈ U (i x) := Classical.choose_spec (cover x)
      let D : MapFamily P := fun x => L (i x) x +
        (verticalInclusion P x).comp (A (i x) ⟨x, hi x⟩)
      have agree (a : ι) (x : X) (ha : x ∈ U a) :
          D x = L a x + (verticalInclusion P x).comp (A a ⟨x, ha⟩) := by
        apply LinearMap.ext
        intro u
        have hv := eqc (i x) a x (hi x) ha u
        rw [← hsub (i x) a x (hi x) ha, LinearMap.sub_apply, map_sub] at hv
        change L (i x) x u + verticalInclusion P x (A (i x) ⟨x, hi x⟩ u) =
          L a x u + verticalInclusion P x (A a ⟨x, ha⟩ u)
        rw [sub_eq_iff_eq_add.mp hv]
        abel
      have hlocal (a : ι) : IsDbarOn P (U a) D :=
        dbarOnOfCorrection P (U a) (e a).open_source (L a) D
          (hL a).1 (A a) (hA a) (agree a)
      refine ⟨D, ?_, ?_⟩
      · intro R C x hr hc'
        exact (hlocal (i x)).1 R C x (hi x) hr hc'
      · intro x u
        exact (hlocal (i x)).2 x (hi x) u

end ComplexFiberBundle.Geometry.ComplexBundles
end