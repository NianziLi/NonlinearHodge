import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothQuotientMorphismCoordinates
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothLinearVerticalContraction

noncomputable section

open TopologicalSpace Filter
open scoped Manifold Topology ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open FrameAlgebra QuotientCoordinates VerticalContraction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, def:dbar_operator and the
translation step of Lemma 2.4 (lem:dbar_affine_space, line 434).
The conjugate base tangent is represented by its graph in the complexified
base tangent. We use the smooth frames of Definition 2.1 and the canonical
maps of the quotient exact sequence. -/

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

namespace VerticalTranslation

/-- Contraction of the covector factor, with the conjugate tangent
written in the graph convention of the quotient charts. -/
def sharp (P : ComplexFiberBundleOver B V X S Y)
    (a : ↥(smoothTensors P)) (x : X) : antiSpace B →ₗ[ℂ] P.T10 x :=
  contractField P a.val x

/-- Addition of the included vertical contraction to a bundle map. -/
def translate (P : ComplexFiberBundleOver B V X S Y)
    (a : ↥(smoothTensors P)) (D : MapFamily P) : MapFamily P :=
  fun x => D x + (verticalInclusion P x).comp (sharp P a x)

/-- The image condition permits restriction of the projected map to
the conjugate base tangent. The restricted map must be the identity. -/
def IsDbar (P : ComplexFiberBundleOver B V X S Y) (D : MapFamily P) : Prop :=
  SmoothMorphism P D ∧ ∀ x : X,
    let L := (baseProjection P x).comp (D x)
    ∃ h : (∀ u, L u ∈ antiSpace B),
      L.codRestrict (antiSpace B) h = LinearMap.id

/-- The contraction frame equivalence has the prescribed ambient columns.
Together with `frameIn_val` this compares the two frame constructions. -/
private theorem frameEquivValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (K : Submodule ℂ (CVec E)) (a : Fin n → CVec E)
    (ha : IsComplexFrame (K : Set (CVec E)) a) (c : Column n) :
    (frameEquiv K a ha c).val = frameMap a c := by
  classical
  let e := frameVectors K a ha
  change K.subtype (∑ i, c i • e i) = ∑ i, c i • a i
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact map_smul K.subtype (c i) (e i)

variable {P : ComplexFiberBundleOver B V X S Y}

/-- Use the source frame of A and the vertical frame of C on their overlap. -/
private def framePair (A C : Patch P) : LocalFramePair P C.m A.n where
  domain := A.dom ∩ C.dom
  isOpen_domain := A.openDom.inter C.openDom
  k := C.k
  e := A.u
  smoothK := fun y hy => C.kSmooth y hy.2
  basisK := fun y hy => C.kFrame y hy.2
  smoothE := fun y hy => A.uSmooth y hy.1
  basisE := fun y hy => A.uFrame y hy.1

private def readColumn {m n : ℕ} (p : LocalFramePair P m n)
    (H : HomField P) (c : Column n) (y : X) : Column m :=
  fun i => p.homRead i y c H

private theorem readColumn_eval {m n : ℕ} (p : LocalFramePair P m n)
    (H : HomField P) (c : Column n) {y : X} (hy : y ∈ p.domain) :
    p.verticalIso y hy (readColumn p H c y) = H y (p.baseIso y hy c) := by
  classical
  have hr : readColumn p H c y =
      (p.verticalIso y hy).symm (H y (p.baseIso y hy c)) := by
    funext i
    change p.homRead i y c H = _
    simp only [LocalFramePair.homRead, dif_pos hy] <;> rfl
  exact (congrArg (p.verticalIso y hy) hr).trans
    ((p.verticalIso y hy).apply_symm_apply _)

/-- Recover the vertical vector from the rows used to test smoothness
of contraction, in the vertical coordinates used by the quotient. -/
private theorem readColumn_apply (A C : Patch P) (H : HomField P)
    (c : Column A.n) {y : X} (ha : y ∈ A.dom) (hc : y ∈ C.dom) :
    C.kMap y (readColumn (framePair A C) H c y) = H y (A.uMap y c) := by
  let p := framePair A C
  have hy : y ∈ p.domain := ⟨ha, hc⟩
  let v : ↥(baseFiber B) := A.uMap y c
  have hu : p.baseIso y hy c = v := by
    apply Subtype.ext
    exact (frameEquivValue (baseFiber B) (fun j => A.u j y) (p.basisE y hy) c).trans
      (frameIn_val (A.uFrame y ha) c).symm
  have hk (d : Column C.m) : C.kMap y d = p.verticalIso y hy d := by
    apply Subtype.ext
    exact (frameIn_val (C.kFrame y hc) d).trans
      (frameEquivValue (P.T10 y) (fun i => C.k i y) (C.kFrame y hc) d).symm
  exact (hk (readColumn p H c y)).trans
    ((readColumn_eval p H c hy).trans (congrArg (H y) hu))

/-- On a basis column the contraction formula selects one smooth tensor
coefficient in each row of the vertical coordinate vector. -/
private theorem readColumn_smooth {m n : ℕ} (p : LocalFramePair P m n)
    (a : ↥(smoothTensors P)) {x : X} (hx : x ∈ p.domain) (j : Fin n) :
    SmoothValueAt 𝓘(ℝ, B × V)
      (readColumn p (contractField P a.val) (unitColumn j)) x := by
  apply smoothColumn_iff.mpr
  intro i
  let e := chartAt (B × V) x
  let f : X → ℂ := fun y => p.homRead i y (unitColumn j) (contractField P a.val)
  have hsrc : x ∈ e.source := mem_chart_source (B × V) x
  have he : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ e x := by
    have h : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ e e.source := by
      apply contMDiffOn_chart
    exact h.contMDiffAt (e.open_source.mem_nhds hsrc)
  have ht : ContDiffAt ℝ ∞ (fun t : B × V => f (e.symm t)) (e x) := by
    have hf : f = fun y => p.tensorRead i j y a.val := by
      funext y
      change p.homRead i y (unitColumn j) (contractField P a.val) =
        p.tensorRead i j y a.val
      rw [contract_in_frame]
      simp [unitColumn, ite_mul]
    rw [hf]
    exact a.property m n p x hx i j
  have hg : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) ∞
      (fun t : B × V => f (e.symm t)) (e x) :=
    contMDiffAt_iff_contDiffAt.mpr ht
  change ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) ∞ f x
  apply (hg.comp x he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hsrc] with y hy
  change f y = f (e.symm (e y))
  rw [e.left_inv hy]

/-- Smoothness follows by composing the smooth contraction with the
canonical vertical inclusion in independently chosen quotient charts. -/
theorem smooth_translate (P : ComplexFiberBundleOver B V X S Y)
    (D : MapFamily P) (hD : SmoothMorphism P D) (a : ↥(smoothTensors P)) :
    SmoothMorphism P (translate P a D) := by
  have hi : SmoothVerticalMap P (verticalInclusion P) :=
    (smoothQuotientMorphismCoordinates P).2.2.2.1
  let H : HomField P := contractField P a.val
  intro A C x ha hc
  apply jointAt_columns.mpr
  intro j
  let c : Column A.n := unitColumn j
  have hx : x ∈ (framePair A C).domain := ⟨ha, hc⟩
  have hr := readColumn_smooth (framePair A C) a hx j
  have hv := joint_apply (hi C C x hc hc) hr
  have hd := jointAt_iff.mp (hD A C x ha hc) c
  apply (hd.add hv).congr_of_eventuallyEq
  filter_upwards [A.openDom.mem_nhds ha, C.openDom.mem_nhds hc] with y hya hyc
  change decode (C.eMap y) (D y (A.uMap y c) +
      verticalInclusion P y (H y (A.uMap y c))) =
    decode (C.eMap y) (D y (A.uMap y c)) +
      decode (C.eMap y) (verticalInclusion P y
        (C.kMap y (readColumn (framePair A C) H c y)))
  rw [map_add, readColumn_apply A C H c hya hyc]

end VerticalTranslation

open VerticalTranslation

/-- Translation by a smooth vertical-valued conjugate covector section.
The projection is unchanged, zero acts trivially, and successive translations
add their tensor parameters. In particular both splitting conditions in
the definition of a dbar-operator are preserved. -/
theorem verticalTensorTranslations (P : ComplexFiberBundleOver B V X S Y)
    (D : MapFamily P) (hD : SmoothMorphism P D) (a b : ↥(smoothTensors P)) :
    (∀ (x : X) (u : ↥(antiSpace B)),
      translate P a D x u = D x u + verticalInclusion P x (contractTensor (a.val x) u)) ∧
    SmoothMorphism P (translate P a D) ∧
    (∀ x : X, (baseProjection P x).comp (translate P a D x) =
      (baseProjection P x).comp (D x)) ∧
    translate P 0 D = D ∧
    translate P a (translate P b D) = translate P (a + b) D ∧
    (IsDbar P D → IsDbar P (translate P a D)) := by
  have hs := smooth_translate P D hD a
  have hqi := (smoothQuotientMorphismCoordinates P).2.2.2.2.2.1
  have hq (x : X) : (baseProjection P x).comp (translate P a D x) =
      (baseProjection P x).comp (D x) := by
    apply LinearMap.ext
    intro u
    let k := sharp P a x u
    have hk : baseProjection P x (verticalInclusion P x k) = 0 :=
      DFunLike.congr_fun (hqi x) k
    change baseProjection P x (D x u + verticalInclusion P x k) =
      baseProjection P x (D x u)
    rw [map_add, hk, add_zero]
  refine ⟨fun _ _ => rfl, hs, hq, ?_, ?_, ?_⟩
  · funext x
    apply LinearMap.ext
    intro u
    let v : ↥(baseFiber B) := u
    change D x u + verticalInclusion P x
      ((contractTensor : TensorAt P x →ₗ[ℂ] HomAt P x) 0 v) = D x u
    rw [map_zero, LinearMap.zero_apply, map_zero, add_zero]
  · funext x
    apply LinearMap.ext
    intro u
    let v : ↥(baseFiber B) := u
    change (D x u + verticalInclusion P x (contractTensor (b.val x) v)) +
        verticalInclusion P x (contractTensor (a.val x) v) =
      D x u + verticalInclusion P x (contractTensor (a.val x + b.val x) v)
    rw [map_add, LinearMap.add_apply, map_add, add_right_comm, add_assoc]
  · intro h
    refine ⟨hs, ?_⟩
    intro x
    rw [hq x]
    exact h.2 x

end ComplexFiberBundle.Geometry.ComplexBundles

end