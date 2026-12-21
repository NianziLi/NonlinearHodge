import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalQuotientCharts

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open QuotientCoordinates

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.4, near line 434.
This is the quotient-coordinate step for translations of bundle morphisms.
The source is the conjugate tangent graph pulled back along P.f and the
target is the quotient by the conjugate vertical subspace. Smoothness is
tested on the local total-space maps, whose base component is the identity. -/

universe u v w z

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

namespace QuotientCoordinates

variable {P : ComplexFiberBundleOver B V X S Y}

namespace Patch

variable (A C : Patch P) {x : X}

def transition (y : X) : QuotCoords A.m A.n →ₗ[ℂ] QuotCoords C.m C.n :=
  (decode (C.eMap y)).comp (A.eMap y)

theorem transition_inverse (ha : x ∈ A.dom) (hc : x ∈ C.dom)
    (v : QuotCoords A.m A.n) : C.transition A x (A.transition C x v) = v := by
  change decode (A.eMap x) (C.eMap x (decode (C.eMap x) (A.eMap x v))) = v
  rw [apply_decode (C.eBij hc), decode_apply (A.eBij ha)]

/-- The quotient frame sends each constant coordinate vector to a smooth section. -/
theorem constantCoordinates (ha : x ∈ A.dom) (v : QuotCoords A.m A.n) :
    SmoothQuotientAt P (fun y => A.eMap y v) x := by
  apply (A.quotientSmooth_iff ha (fun y => A.eMap y v)).mpr
  have h : SmoothValueAt 𝓘(ℝ, B × V) (fun _ : X => v) x := contMDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [A.openDom.mem_nhds ha] with y hy
  rw [decode_apply (A.eBij hy)]

/-- A change of quotient coordinates is obtained by recovering the surviving
coordinates of a smooth section of the first frame in the second frame. -/
theorem transition_smooth (ha : x ∈ A.dom) (hc : x ∈ C.dom) :
    JointAt 𝓘(ℝ, B × V) (A.transition C) x := by
  apply jointAt_iff.mpr
  intro v
  exact (C.quotientSmooth_iff hc (fun y => A.eMap y v)).mp
    (A.constantCoordinates ha v)

theorem inclusion_smooth (ha : x ∈ A.dom) (hc : x ∈ C.dom) :
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.eMap y)).comp
      ((verticalInclusion P y).comp (A.kMap y))) x := by
  apply jointAt_iff.mpr
  intro v
  have h := jointAt_iff.mp (A.transition_smooth C ha hc) (v, 0)
  apply h.congr_of_eventuallyEq
  filter_upwards [A.openDom.mem_nhds ha] with y hy
  change decode (C.eMap y) (verticalInclusion P y (A.kMap y v)) =
    decode (C.eMap y) (A.eMap y (v, 0))
  rw [A.inclusion_formula hy]

theorem projection_smooth (ha : x ∈ A.dom) (hc : x ∈ C.dom) :
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.sMap y)).comp
      ((baseProjection P y).comp (A.eMap y))) x := by
  apply jointAt_iff.mpr
  intro v
  have h := jointAt_iff.mp (A.transition_smooth C ha hc) v
  apply (smoothPair_iff.mp h).2.congr_of_eventuallyEq
  filter_upwards [C.openDom.mem_nhds hc] with y hy
  let d := decode (C.eMap y) (A.eMap y v)
  change decode (C.sMap y) (baseProjection P y (A.eMap y v)) = d.2
  apply (C.sBij hy).1
  rw [apply_decode (C.sBij hy)]
  have hd : C.eMap y d = A.eMap y v := apply_decode (C.eBij hy) _
  exact (congrArg (baseProjection P y) hd.symm).trans
    (C.projection_formula hy d.1 d.2)

def sourceTransition (y : X) : Column A.n →ₗ[ℂ] Column C.n :=
  (decode (C.uMap y)).comp (A.uMap y)

/-- The right block of the projected lifted frame is the conjugate base frame. -/
theorem sourceTransition_smooth (ha : x ∈ A.dom) (hc : x ∈ C.dom) :
    JointAt 𝓘(ℝ, B × V) (A.sourceTransition C) x := by
  apply jointAt_iff.mpr
  intro v
  have h := jointAt_iff.mp (A.projection_smooth C ha hc) (0, (0, v))
  apply (smoothPair_iff.mp h).2.congr_of_eventuallyEq
  filter_upwards [A.openDom.mem_nhds ha, C.openDom.mem_nhds hc] with y hya hyc
  let d := decode (C.uMap y) (A.uMap y v)
  have he : C.sMap y (0, d) = baseProjection P y (A.eMap y (0, (0, v))) := by
    rw [A.projection_formula hya, C.base_right hyc, A.base_right hya]
    have hd : C.uMap y d = A.uMap y v := apply_decode (C.uBij hyc) _
    exact congrArg (fun t : antiSpace B => t.val) hd
  change d = (decode (C.sMap y) (baseProjection P y (A.eMap y (0, (0, v))))).2
  rw [← he, decode_apply (C.sBij hyc)]

end Patch

/-- Fiberwise complex-linear maps from the pulled-back conjugate base tangent
into the quotient of the complexified tangent. -/
abbrev MapFamily (P : ComplexFiberBundleOver B V X S Y) :=
  (y : X) → antiSpace B →ₗ[ℂ] QuotientFiber P y

def localMatrix (A C : Patch P) (D : MapFamily P) (y : X) :
    Column A.n →ₗ[ℂ] QuotCoords C.m C.n :=
  (decode (C.eMap y)).comp ((D y).comp (A.uMap y))

/-- Smoothness in independently chosen source and target trivializations. -/
def SmoothMorphism (P : ComplexFiberBundleOver B V X S Y) (D : MapFamily P) : Prop :=
  ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
    JointAt 𝓘(ℝ, B × V) (localMatrix A C D) x

def SmoothVerticalMap (P : ComplexFiberBundleOver B V X S Y)
    (L : (y : X) → P.T10 y →ₗ[ℂ] QuotientFiber P y) : Prop :=
  ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.eMap y)).comp
      ((L y).comp (A.kMap y))) x

def SmoothProjectionMap (P : ComplexFiberBundleOver B V X S Y)
    (L : (y : X) → QuotientFiber P y →ₗ[ℂ] CVec B) : Prop :=
  ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.sMap y)).comp
      ((L y).comp (A.eMap y))) x

/-- Each point has an adapted neighborhood on which every scalar matrix
entry of the map in the indicated frames is smooth. -/
def HasSmoothMatrices (P : ComplexFiberBundleOver B V X S Y) (D : MapFamily P) : Prop :=
  ∀ x : X, ∃ A : Patch P, x ∈ A.dom ∧
    ∀ y ∈ A.dom, MatrixAt 𝓘(ℝ, B × V) (localMatrix A A D) y

theorem smoothMorphism_iff_matrices (D : MapFamily P) :
    SmoothMorphism P D ↔ HasSmoothMatrices P D := by
  constructor
  · intro h x
    obtain ⟨A, hx⟩ := patches_cover P x
    refine ⟨A, hx, ?_⟩
    intro y hy
    exact jointAt_iff_entries.mp (h A A y hy hy)
  · intro h A C x ha hc
    obtain ⟨G, hg, hentries⟩ := h x
    have hm := jointAt_iff_entries.mpr (hentries x hg)
    have hs := A.sourceTransition_smooth G ha hg
    have ht := G.transition_smooth C hg hc
    apply jointAt_iff.mpr
    intro v
    have h₁ := jointAt_iff.mp hs v
    have h₂ := joint_apply hm h₁
    have h₃ := joint_apply ht h₂
    apply h₃.congr_of_eventuallyEq
    filter_upwards [G.openDom.mem_nhds hg] with y hy
    change decode (C.eMap y) (D y (A.uMap y v)) =
      decode (C.eMap y) (G.eMap y (decode (G.eMap y)
        (D y (G.uMap y (decode (G.uMap y) (A.uMap y v))))))
    rw [apply_decode (G.eBij hy), apply_decode (G.uBij hy)]

end QuotientCoordinates

/-- The adapted frames cover X. On every such neighborhood the quotient
frame is precisely the classes of k and h, its coordinates characterize
smooth quotient sections, and the canonical maps have the two block
formulas. The changes of quotient coordinates have smooth inverses.
The final equivalence is the matrix criterion for arbitrary fiberwise maps. -/
theorem smoothQuotientMorphismCoordinates
    (P : ComplexFiberBundleOver B V X S Y) :
    (∀ x : X, ∃ A : Patch P, x ∈ A.dom) ∧
    (∀ A : Patch P, ∀ x ∈ A.dom,
      Function.Bijective (A.kMap x) ∧
      Function.Bijective (A.uMap x) ∧
      Function.Bijective (A.sMap x) ∧
      Function.Bijective (A.eMap x) ∧
      (∀ c : TotalCoords A.m A.n,
        (barred (P.T10 x)).mkQ (A.totalMap x c) = A.eMap x (c.1.2, c.2)) ∧
      (∀ i, A.eMap x (unitColumn i, 0) = (barred (P.T10 x)).mkQ (A.k i x)) ∧
      (∀ j, A.eMap x (0, (unitColumn j, 0)) =
          (barred (P.T10 x)).mkQ (A.h (Sum.inl j) x) ∧
        A.eMap x (0, (0, unitColumn j)) =
          (barred (P.T10 x)).mkQ (A.h (Sum.inr j) x)) ∧
      (∀ v : QuotCoords A.m A.n, SmoothQuotientAt P (fun y => A.eMap y v) x) ∧
      (∀ s : (y : X) → QuotientFiber P y,
        SmoothQuotientAt P s x ↔ SmoothValueAt 𝓘(ℝ, B × V)
          (fun y => decode (A.eMap y) (s y)) x) ∧
      (∀ v : Column A.m, verticalInclusion P x (A.kMap x v) = A.eMap x (v, 0)) ∧
      (∀ (v : Column A.m) (w : Column A.n × Column A.n),
        baseProjection P x (A.eMap x (v, w)) = A.sMap x w)) ∧
    (∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
      JointAt 𝓘(ℝ, B × V) (A.transition C) x ∧
      JointAt 𝓘(ℝ, B × V) (C.transition A) x ∧
      (∀ v, C.transition A x (A.transition C x v) = v)) ∧
    SmoothVerticalMap P (verticalInclusion P) ∧
    SmoothProjectionMap P (baseProjection P) ∧
    (∀ x : X, (baseProjection P x).comp (verticalInclusion P x) = 0) ∧
    (∀ D : MapFamily P, SmoothMorphism P D ↔ HasSmoothMatrices P D) := by
  refine ⟨patches_cover P, ?_, ?_, ?_, ?_, projection_inclusion P, ?_⟩
  · intro A x hx
    exact ⟨A.kBij hx, A.uBij hx, A.sBij hx, A.eBij hx, A.classTotal hx,
      (A.classVectors x).1, (A.classVectors x).2, A.constantCoordinates hx,
      A.quotientSmooth_iff hx, A.inclusion_formula hx, A.projection_formula hx⟩
  · intro A C x ha hc
    exact ⟨A.transition_smooth C ha hc, C.transition_smooth A hc ha,
      A.transition_inverse C ha hc⟩
  · intro A C x ha hc
    exact A.inclusion_smooth C ha hc
  · intro A C x ha hc
    exact A.projection_smooth C ha hc
  · intro D
    exact smoothMorphism_iff_matrices D

end ComplexFiberBundle.Geometry.ComplexBundles
end
