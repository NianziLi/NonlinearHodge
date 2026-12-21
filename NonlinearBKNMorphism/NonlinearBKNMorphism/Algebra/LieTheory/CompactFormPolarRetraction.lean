import NonlinearBKNMorphism.Algebra.LieTheory.HermitianFrameDiagonalization

noncomputable section
open Set Filter
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open scoped Manifold Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.Algebra.CompactFormPolarRetraction

private theorem closed_all {X : Type*} [TopologicalSpace X] {ι : Type*}
    {P : X → ι → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  have e : {x | ∀ i, P x i} = ⋂ i, {x | P x i} := by
    apply Set.ext
    intro x
    simp
  rw [e]
  exact isClosed_iInter h

private theorem continuous_sum {X W ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] (s : Finset ι) (f : ι → X → W)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- A continuous expression on a closed family of compact choices descends
when its value is independent of the permissible choice. -/
private theorem descend {X C Y : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [CompactSpace C] [TopologicalSpace Y] (R : Set (X × C)) (hr : IsClosed R)
    (surj : ∀ x, ∃ c, (x,c) ∈ R) (f : X → Y) (g : X × C → Y)
    (cg : Continuous g) (agree : ∀ z ∈ R, f z.1 = g z) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have e : f ⁻¹' s = Prod.fst '' (R ∩ g ⁻¹' s) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨c,hc⟩ := surj x
      refine ⟨(x,c),⟨hc,?_⟩,rfl⟩
      change g (x,c) ∈ s
      rw [← agree _ hc]
      exact hx
    · rintro ⟨z,⟨hz,has⟩,rfl⟩
      change f z.1 ∈ s
      rw [agree z hz]
      exact has
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hr.inter (hs.preimage cg))

private theorem continuous_positive_power {X : Type*} [TopologicalSpace X]
    (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g)
    (hp : ∀ x, 0 < f x) : Continuous (fun x => f x ^ g x) := by
  have e : (fun x => f x ^ g x) =
      (fun x => Real.exp (Real.log (f x) * g x)) := by
    funext x
    exact Real.rpow_def_of_pos (hp x) (g x)
  rw [e]
  exact Real.continuous_exp.comp ((cf.log (fun x => (hp x).ne')).mul cg)

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem opMulApp (T U : Op E) (x : E) : (T * U) x = T (U x) := rfl
private theorem opOneApp (x : E) : (1 : Op E) x = x := rfl

private theorem intertwine {B : E →L[ℂ] Op E} {T : Op E}
    (h : Preserves B T) (x : E) : T * B x = B (T x) * T := by
  apply ContinuousLinearMap.ext
  exact h x

private theorem pres_product {B : E →L[ℂ] Op E} {T U : Op E}
    (ht : Preserves B T) (hu : Preserves B U) : Preserves B (T * U) := by
  intro x y
  change T (U (B x y)) = B (T (U x)) (T (U y))
  rw [hu x y, ht (U x) (U y)]

private theorem in_aut {B : E →L[ℂ] Op E} {T : Op E}
    (h : T ∈ identityAut B) : T ∈ automorphisms B := by
  obtain ⟨_,_,hc,_,ht⟩ := h
  exact hc ht

private theorem aut_inj {B : E →L[ℂ] Op E} {T : Op E}
    (h : T ∈ identityAut B) : Function.Injective T := by
  obtain ⟨_,U,_,_,hu⟩ := in_aut h
  intro x y he
  have ex : U (T x) = x := by rw [← opMulApp U T x, hu, opOneApp]
  have ey : U (T y) = y := by rw [← opMulApp U T y, hu, opOneApp]
  exact ex.symm.trans ((congrArg U he).trans ey)

private theorem aut_product {B : E →L[ℂ] Op E} {T U : Op E}
    (ht : T ∈ automorphisms B) (hu : U ∈ automorphisms B) :
    T * U ∈ automorphisms B := by
  obtain ⟨pt,R,pr,htr,hrt⟩ := ht
  obtain ⟨pu,S,ps,hus,hsu⟩ := hu
  refine ⟨pres_product pt pu,S * R,pres_product ps pr,?_,?_⟩
  · rw [mul_assoc, ← mul_assoc U, hus, one_mul, htr]
  · rw [mul_assoc, ← mul_assoc R, hrt, one_mul, hsu]

private theorem one_component (B : E →L[ℂ] Op E) : (1 : Op E) ∈ identityAut B := by
  have p : Preserves B (1 : Op E) := fun _ _ => rfl
  refine ⟨{1},isPreconnected_singleton,?_,rfl,rfl⟩
  exact Set.singleton_subset_iff.mpr ⟨p,1,p,one_mul _,one_mul _⟩

private theorem component_product {B : E →L[ℂ] Op E} {T U : Op E}
    (ht : T ∈ identityAut B) (hu : U ∈ identityAut B) : T * U ∈ identityAut B := by
  obtain ⟨C,hc,sc,oc,tc⟩ := ht
  obtain ⟨D,hd,sd,od,ud⟩ := hu
  let f : Op E × Op E → Op E := fun p => p.1 * p.2
  have cf : Continuous f := continuous_fst.mul continuous_snd
  refine ⟨f '' (C ×ˢ D),(hc.prod hd).image f cf.continuousOn,?_,
    ⟨(1,1),⟨oc,od⟩,one_mul _⟩,⟨(T,U),⟨tc,ud⟩,rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact aut_product (sc hp.1) (sd hp.2)

private theorem component_curve (B : E →L[ℂ] Op E) (c : ℝ → Op E)
    (cc : Continuous c) (h0 : c 0 = 1) (hp : ∀ t, Preserves B (c t))
    (hi : ∀ t, c (-t) * c t = 1) (t : ℝ) : c t ∈ identityAut B := by
  refine ⟨Set.range c,isPreconnected_range cc,?_,⟨0,h0⟩,⟨t,rfl⟩⟩
  rintro _ ⟨s,rfl⟩
  refine ⟨hp s,c (-s),hp (-s),?_,hi s⟩
  simpa only [neg_neg] using hi (-s)

private theorem left_inverse_unique {T R S : Op E} (hr : R * T = 1) (hs : T * S = 1) :
    R = S := by
  calc
    R = R * (T * S) := by rw [hs, mul_one]
    _ = S := by rw [← mul_assoc, hr, one_mul]

namespace Herm

variable (H : Herm E)

def gain (a : Op E) (b : Frame H) (i : Index E) : ℝ :=
  (H.pair (a (b.val i)) (a (b.val i))).re

theorem gain_pos (a : Op E) (ha : Function.Injective a) (b : Frame H) (i : Index E) :
    0 < H.gain a b i := by
  unfold gain
  apply H.pos
  intro e
  exact H.frame_ne b i (ha (e.trans (map_zero a).symm))

end Herm

variable [FiniteDimensional ℂ E]

namespace Herm

variable (H : Herm E)

/-- A finite sum of rank-one operators for the prescribed pairing. -/
def rankSum (v w : Index E → E) : Op E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ∑ i, H.pair x (v i) • w i
    map_add' := by
      intro x y
      simp only [H.add, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      change (∑ i, H.pair (a • x) (v i) • w i) =
        a • ∑ i, H.pair x (v i) • w i
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [H.smul, mul_smul] }

/-- Reconstruct an operator from its values on an orthonormal frame. -/
def assemble (b : Frame H) : (Index E → E) →L[ℂ] Op E :=
  LinearMap.toContinuousLinearMap {
    toFun := H.rankSum b.val
    map_add' := by
      intro z w
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i, H.pair x (b.val i) • (z i + w i)) =
        (∑ i, H.pair x (b.val i) • z i) + ∑ i, H.pair x (b.val i) • w i
      simp only [smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r z
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i, H.pair x (b.val i) • (r • z i)) =
        r • ∑ i, H.pair x (b.val i) • z i
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }

theorem assemble_values (b : Frame H) (T : Op E) :
    H.assemble b (fun i => T (b.val i)) = T := by
  apply ContinuousLinearMap.ext
  intro x
  change (∑ i, H.pair x (b.val i) • T (b.val i)) = T x
  calc
    _ = T (∑ i, H.pair x (b.val i) • b.val i) := by
      simp only [map_sum, map_smul]
    _ = T x := congrArg T (H.expand b x).symm

theorem op_ext (b : Frame H) {T U : Op E}
    (e : ∀ i, T (b.val i) = U (b.val i)) : T = U := by
  calc
    T = H.assemble b (fun i => T (b.val i)) := (H.assemble_values b T).symm
    _ = H.assemble b (fun i => U (b.val i)) := congrArg (H.assemble b) (funext e)
    _ = U := H.assemble_values b U

def spec (b : Frame H) : (Index E → ℂ) →L[ℂ] Op E :=
  let d : (Index E → ℂ) →ₗ[ℂ] (Index E → E) := {
    toFun := fun r i => r i • b.val i
    map_add' := by
      intro r s
      funext i
      exact add_smul (r i) (s i) (b.val i)
    map_smul' := by
      intro c r
      funext i
      exact mul_smul c (r i) (b.val i) }
  (H.assemble b).comp d.toContinuousLinearMap

theorem spec_apply (b : Frame H) (r : Index E → ℂ) (x : E) :
    H.spec b r x = ∑ i, (H.pair x (b.val i) * r i) • b.val i := by
  change (∑ i, H.pair x (b.val i) • (r i • b.val i)) = _
  simp only [smul_smul]

theorem spec_basis (b : Frame H) (r : Index E → ℂ) (i : Index E) :
    H.spec b r (b.val i) = r i • b.val i := by
  rw [H.spec_apply, Finset.sum_eq_single i]
  · rw [H.frame_unit, one_mul]
  · intro j _ hji
    rw [H.frame_orth b hji.symm, zero_mul, zero_smul]
  · simp

theorem spec_eq (b : Frame H) (T : Op E) (r : Index E → ℂ)
    (ht : ∀ i, T (b.val i) = r i • b.val i) : H.spec b r = T := by
  apply H.op_ext b
  intro i
  rw [H.spec_basis, ht i]

theorem spec_coeff (b : Frame H) (r : Index E → ℂ) (x : E) (i : Index E) :
    H.pair (H.spec b r x) (b.val i) = H.pair x (b.val i) * r i := by
  rw [H.spec_apply]
  exact H.coeff_sum b (fun j => H.pair x (b.val j) * r j) i

/-- The eigenvector computation also covers zero brackets. -/
theorem eigen_action (b : Frame H) (T : Op E) (r : Index E → ℂ)
    (ht : ∀ i, T (b.val i) = r i • b.val i)
    {x : E} {l : ℂ} (hx : T x = l • x)
    (q : Index E → ℂ) (a : ℂ) (hq : ∀ i, r i = l → q i = a) :
    H.spec b q x = a • x := by
  apply H.test b
  intro i
  rw [H.spec_coeff, H.smul]
  have hi : H.pair x (b.val i) * r i = l * H.pair x (b.val i) := by
    rw [← H.spec_coeff b r x i, H.spec_eq b T r ht, hx, H.smul]
  by_cases h0 : H.pair x (b.val i) = 0
  · rw [h0, zero_mul, mul_zero]
  · have hri : r i = l := mul_left_cancel₀ h0 (hi.trans (mul_comm _ _))
    rw [hq i hri, mul_comm]

theorem preserves_of_frame (b : Frame H) (B : E →L[ℂ] Op E) (T : Op E)
    (h : ∀ i j, T (B (b.val i) (b.val j)) = B (T (b.val i)) (T (b.val j))) :
    Preserves B T := by
  have col (j : Index E) :
      T * B.flip (b.val j) = B.flip (T (b.val j)) * T := by
    apply H.op_ext b
    intro i
    exact h i j
  intro x y
  have row : T * B x = B (T x) * T := by
    apply H.op_ext b
    intro j
    exact DFunLike.congr_fun (col j) x
  exact DFunLike.congr_fun row y

/-- The adjoint in orthonormal coordinates. -/
def dualMap (T : Op E) : Op E :=
  H.rankSum (fun i => T (H.standard.val i)) H.standard.val

theorem dual_right (T : Op E) (x y : E) :
    H.pair (T x) y = H.pair x (H.dualMap T y) := by
  let b := H.standard
  have hc (i : Index E) :
      H.pair (H.dualMap T y) (b.val i) = H.pair y (T (b.val i)) :=
    H.coeff_sum b (fun j => H.pair y (T (b.val j))) i
  have hi (i : Index E) :
      H.pair (T (b.val i)) y = H.pair (b.val i) (H.dualMap T y) := by
    rw [← H.symm y (T (b.val i)), ← H.symm (H.dualMap T y) (b.val i), hc]
  change H.lin y (T x) = H.lin (H.dualMap T y) x
  rw [H.expand b x]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.lin_apply, H.lin_apply, hi]

theorem dual_left (T : Op E) (x y : E) :
    H.pair (H.dualMap T x) y = H.pair x (T y) := by
  rw [← H.symm y (H.dualMap T x), ← H.dual_right, H.symm]

/-- Unit vectors belong to the compact image of a product of disks. -/
theorem bounded_units :
    ∃ C : Set E, IsCompact C ∧ ∀ v, H.pair v v = 1 → v ∈ C := by
  let b := H.standard
  let D := Metric.closedBall (0 : ℂ) 1
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : (Index E → ↥D) → E := fun c => ∑ i, (c i).val • b.val i
  have cf : Continuous f := by
    exact continuous_sum Finset.univ
      (fun i (c : Index E → ↥D) => (c i).val • b.val i)
      (fun i => (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const)
  refine ⟨Set.range f,isCompact_range cf,?_⟩
  intro x hx
  have hm (i : Index E) : H.pair x (b.val i) ∈ D := by
    change H.pair x (b.val i) ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact H.coefficient_bound x (b.val i) hx (H.frame_unit b i)
  exact ⟨fun i => ⟨H.pair x (b.val i),hm i⟩,(H.expand b x).symm⟩

theorem compact_frames (ch : Continuous (fun p : E × E => H.pair p.1 p.2)) :
    CompactSpace (Frame H) := by
  obtain ⟨C,hC,hb⟩ := H.bounded_units
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC
  let f : (Index E → ↥C) → (Index E → E) := fun v i => (v i).val
  have cf : Continuous f := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  let S : Set (Index E → E) :=
    {b | ∀ i j, H.pair (b i) (b j) = if i = j then 1 else 0}
  have hs : IsClosed S := by
    unfold S
    apply closed_all
    intro i
    apply closed_all
    intro j
    have ci : Continuous (fun b : Index E → E => b i) := continuous_apply i
    have cj : Continuous (fun b : Index E → E => b j) := continuous_apply j
    have cm : Continuous (fun b : Index E → E => (b i,b j)) := ci.prodMk cj
    have cp : Continuous (fun b : Index E → E => H.pair (b i) (b j)) :=
      ch.comp cm
    exact isClosed_eq cp continuous_const
  have sub : S ⊆ Set.range f := by
    intro b he
    have hv (i : Index E) : b i ∈ C :=
      hb (b i) (H.frame_unit ⟨b,he⟩ i)
    exact ⟨fun i => ⟨b i,hv i⟩,rfl⟩
  have hc : IsCompact S := (isCompact_range cf).of_isClosed_subset hs sub
  exact isCompact_iff_compactSpace.mp hc

end Herm

/-- Trace on the complex endomorphism space. -/
def traceOp : Op E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => LinearMap.trace ℂ E T.toLinearMap
    map_add' := fun T U => (LinearMap.trace ℂ E).map_add T.toLinearMap U.toLinearMap
    map_smul' := fun c T => (LinearMap.trace ℂ E).map_smul c T.toLinearMap }

/-- The Killing form, where B is the adjoint Lie algebra map. -/
def kForm (B : E →L[ℂ] Op E) (x y : E) : ℂ := traceOp (B x * B y)

private theorem trace_cyclic (T U : Op E) : traceOp (T * U) = traceOp (U * T) := by
  let t : Module.End ℂ E := T.toLinearMap
  let u : Module.End ℂ E := U.toLinearMap
  change LinearMap.trace ℂ E (t * u) = LinearMap.trace ℂ E (u * t)
  rw [LinearMap.trace_mul_comm]

private theorem ksym (B : E →L[ℂ] Op E) (x y : E) : kForm B x y = kForm B y x :=
  trace_cyclic (B x) (B y)

private theorem kaddL (B : E →L[ℂ] Op E) (x y z : E) :
    kForm B (x + y) z = kForm B x z + kForm B y z := by
  unfold kForm
  rw [map_add B, add_mul, map_add]

private theorem kaddR (B : E →L[ℂ] Op E) (x y z : E) :
    kForm B x (y + z) = kForm B x y + kForm B x z := by
  unfold kForm
  rw [map_add B, mul_add, map_add]

private theorem ksubL (B : E →L[ℂ] Op E) (x y z : E) :
    kForm B (x - y) z = kForm B x z - kForm B y z := by
  unfold kForm
  rw [map_sub B, sub_mul, map_sub]

private theorem ksubR (B : E →L[ℂ] Op E) (x y z : E) :
    kForm B x (y - z) = kForm B x y - kForm B x z := by
  unfold kForm
  rw [map_sub B, mul_sub, map_sub]

private theorem ksmulL (B : E →L[ℂ] Op E) (c : ℂ) (x y : E) :
    kForm B (c • x) y = c * kForm B x y := by
  unfold kForm
  rw [map_smul B, smul_mul_assoc, map_smul, smul_eq_mul]

private theorem ksmulR (B : E →L[ℂ] Op E) (c : ℂ) (x y : E) :
    kForm B x (c • y) = c * kForm B x y := by
  unfold kForm
  rw [map_smul B, mul_smul_comm, map_smul, smul_eq_mul]

private theorem knegR (B : E →L[ℂ] Op E) (x y : E) :
    kForm B x (-y) = -kForm B x y := by
  unfold kForm
  rw [map_neg B, mul_neg, map_neg]

private theorem k_invariant {B : E →L[ℂ] Op E} {T U : Op E}
    (ht : Preserves B T) (htu : T * U = 1) (hut : U * T = 1) (x y : E) :
    kForm B (T x) (T y) = kForm B x y := by
  have he : B (T x) * B (T y) * T = T * (B x * B y) := by
    rw [mul_assoc, ← intertwine ht y, ← mul_assoc, ← intertwine ht x, mul_assoc]
  unfold kForm
  calc
    traceOp (B (T x) * B (T y)) = traceOp ((B (T x) * B (T y) * T) * U) := by
      rw [mul_assoc (B (T x) * B (T y)), htu, mul_one]
    _ = traceOp (B x * B y) := by
      rw [he, trace_cyclic _ U, ← mul_assoc, hut, one_mul]

private theorem k_ad_invariant (B : E →L[ℂ] Op E)
    (hc : ∀ x y, B (B x y) = B x * B y - B y * B x) (x y z : E) :
    kForm B (B x y) z + kForm B y (B x z) = 0 := by
  unfold kForm
  rw [hc x y, hc x z, ← map_add]
  have he : (B x * B y - B y * B x) * B z + B y * (B x * B z - B z * B x) =
      B x * (B y * B z) - (B y * B z) * B x := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [he, map_sub, trace_cyclic (B x), sub_self]

end Operators

section ScalarOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private theorem realAction (r : ℝ) (x : E) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

variable [SMulCommClass ℂ ℝ E]

private theorem op_mul_real_smul (a : Op E) (r : ℝ) (T : Op E) :
    a * (r • T) = r • (a * T) := by
  rw [mul_smul_comm]

end ScalarOperators

section RealOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [SMulCommClass ℝ ℂ E] [SMulCommClass ℂ ℝ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ (Op E)]

/-- Composition with the pointwise real module structure. -/
private def leftProduct (a : Op E) : Op E →L[ℝ] Op E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => a * b
    map_add' := fun b c => mul_add a b c
    map_smul' := fun r b => op_mul_real_smul a r b }

private def realProduct : Op E →L[ℝ] Op E →L[ℝ] Op E :=
  LinearMap.toContinuousLinearMap {
    toFun := leftProduct
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro c
      change (a + b) * c = a * c + b * c
      exact add_mul a b c
    map_smul' := by
      intro r a
      apply ContinuousLinearMap.ext
      intro b
      change (r • a) * b = r • (a * b)
      rw [smul_mul_assoc] }

private theorem smooth_product {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → Op E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x * g x) := by
  have h := (realProduct (E := E)).contDiff.comp hf
  exact h.clm_apply hg

private theorem product_deriv {f g : ℝ → Op E} {v w : Op E}
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) :
    HasDerivAt (fun t => f t * g t) (v * g 0 + f 0 * w) 0 := by
  have h := (realProduct (E := E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  exact h.clm_apply hg

namespace Herm

variable (H : Herm E)

/-- The adjoint is a continuous real linear operator on the operator space. -/
def dag : Op E →L[ℝ] Op E :=
  LinearMap.toContinuousLinearMap {
    toFun := H.dualMap
    map_add' := by
      intro T U
      apply ContinuousLinearMap.ext
      intro x
      apply H.ext_left
      intro y
      change H.pair (H.dualMap (T + U) x) y =
        H.pair (H.dualMap T x + H.dualMap U x) y
      rw [H.dual_left, add_apply, H.add_right,
        H.add, H.dual_left, H.dual_left]
    map_smul' := by
      intro r T
      apply ContinuousLinearMap.ext
      intro x
      apply H.ext_left
      intro y
      change H.pair (H.dualMap (r • T) x) y = H.pair (r • H.dualMap T x) y
      rw [H.dual_left, smul_apply, ← realAction r (T y),
        H.smul_right, Complex.conj_ofReal, ← realAction r (H.dualMap T x),
        H.smul, H.dual_left] }

theorem dag_right (T : Op E) (x y : E) :
    H.pair (T x) y = H.pair x (H.dag T y) := H.dual_right T x y

theorem dag_left (T : Op E) (x y : E) :
    H.pair (H.dag T x) y = H.pair x (T y) := H.dual_left T x y

theorem dag_one : H.dag 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply H.ext_left
  intro y
  rw [H.dag_left, opOneApp, opOneApp]

theorem dag_dag (T : Op E) : H.dag (H.dag T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply H.ext_left
  intro y
  rw [H.dag_left, ← H.dag_right]

theorem dag_mul (T U : Op E) : H.dag (T * U) = H.dag U * H.dag T := by
  apply ContinuousLinearMap.ext
  intro x
  apply H.ext_left
  intro y
  simp only [opMulApp, H.dag_left]

theorem dag_smul (c : ℂ) (T : Op E) : H.dag (c • T) = conj c • H.dag T := by
  apply ContinuousLinearMap.ext
  intro x
  apply H.ext_left
  intro y
  rw [H.dag_left, smul_apply, H.smul_right, smul_apply, H.smul, H.dag_left]

theorem dag_spec (b : Frame H) (r : Index E → ℂ) :
    H.dag (H.spec b r) = H.spec b (fun i => conj (r i)) := by
  apply H.op_ext b
  intro i
  apply H.test b
  intro j
  rw [H.dag_left, H.spec_basis, H.spec_basis, H.smul_right, H.smul]
  by_cases e : i = j
  · subst j
    rfl
  · rw [H.frame_orth b e, mul_zero, mul_zero]

theorem self_diagonal (T : Op E) (ht : H.dag T = T) :
    ∃ b : Frame H, ∃ r : Index E → ℝ,
      ∀ i, T (b.val i) = (r i : ℂ) • b.val i := by
  apply H.diagonalize T.toLinearMap
  intro x y
  change H.pair (T x) y = H.pair x (T y)
  rw [H.dag_right, ht]

def gram (a : Op E) : Op E := H.dag a * a

theorem gram_pair (a : Op E) (x y : E) :
    H.pair (H.gram a x) y = H.pair (a x) (a y) := H.dag_left a (a x) y

theorem gram_self (a : Op E) : H.dag (H.gram a) = H.gram a := by
  unfold gram
  rw [H.dag_mul, H.dag_dag]

theorem gram_positive (a : Op E) (ha : Function.Injective a) (x : E) (hx : x ≠ 0) :
    0 < (H.pair (H.gram a x) x).re := by
  rw [H.gram_pair]
  exact H.pos (a x) fun e => hx (ha (e.trans (map_zero a).symm))

def Diagonal (a : Op E) (b : Frame H) : Prop :=
  ∀ i, H.gram a (b.val i) = (H.gain a b i : ℂ) • b.val i

theorem gram_frame (a : Op E) : ∃ b : Frame H, H.Diagonal a b := by
  obtain ⟨b,r,hr⟩ := H.self_diagonal (H.gram a) (H.gram_self a)
  refine ⟨b,?_⟩
  intro i
  have he : H.gain a b i = r i := by
    unfold gain
    rw [← H.gram_pair, hr i, H.smul, H.frame_unit, mul_one,
      Complex.ofReal_re]
  rw [he]
  exact hr i

def basisFor (a : Op E) : Frame H := (H.gram_frame a).choose

theorem basisFor_eq (a : Op E) : H.Diagonal a (H.basisFor a) :=
  (H.gram_frame a).choose_spec

/-- The real spectral power of the positive operator a* a. -/
def power (a : Op E) (s : ℝ) : Op E :=
  H.spec (H.basisFor a) (fun i => ((H.gain a (H.basisFor a) i ^ s : ℝ) : ℂ))

theorem power_on (a : Op E) (s r : ℝ) (x : E)
    (hx : H.gram a x = (r : ℂ) • x) :
    H.power a s x = ((r ^ s : ℝ) : ℂ) • x := by
  unfold power
  refine H.eigen_action (H.basisFor a) (H.gram a)
    (fun i => (H.gain a (H.basisFor a) i : ℂ)) (H.basisFor_eq a) hx _ _ ?_
  intro i hi
  have hi' : H.gain a (H.basisFor a) i = r := Complex.ofReal_injective hi
  change ((H.gain a (H.basisFor a) i ^ s : ℝ) : ℂ) = ((r ^ s : ℝ) : ℂ)
  rw [hi']

theorem power_by_frame (a : Op E) (b : Frame H) (hb : H.Diagonal a b) (s : ℝ) :
    H.power a s = H.spec b (fun i => ((H.gain a b i ^ s : ℝ) : ℂ)) := by
  apply H.op_ext b
  intro i
  rw [H.spec_basis]
  exact H.power_on a s _ _ (hb i)

theorem power_zero (a : Op E) : H.power a 0 = 1 := by
  apply H.op_ext (H.basisFor a)
  intro i
  rw [H.power_on a 0 _ _ (H.basisFor_eq a i), Real.rpow_zero,
    Complex.ofReal_one, one_smul, opOneApp]

theorem power_one (a : Op E) : H.power a 1 = H.gram a := by
  apply H.op_ext (H.basisFor a)
  intro i
  rw [H.power_on a 1 _ _ (H.basisFor_eq a i), Real.rpow_one]
  exact (H.basisFor_eq a i).symm

theorem power_mul (a : Op E) (ha : Function.Injective a) (s t : ℝ) :
    H.power a s * H.power a t = H.power a (s + t) := by
  apply H.op_ext (H.basisFor a)
  intro i
  have he := H.basisFor_eq a i
  rw [opMulApp, H.power_on a t _ _ he, map_smul, H.power_on a s _ _ he,
    H.power_on a (s + t) _ _ he, smul_smul,
    Real.rpow_add (H.gain_pos a ha (H.basisFor a) i), Complex.ofReal_mul, mul_comm]

theorem power_self (a : Op E) (s : ℝ) : H.dag (H.power a s) = H.power a s := by
  simp only [power, H.dag_spec, Complex.conj_ofReal]

theorem power_unit (a : Op E) (ha : H.gram a = 1) (s : ℝ) : H.power a s = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have he : H.gram a x = ((1 : ℝ) : ℂ) • x := by
    rw [ha, opOneApp, Complex.ofReal_one, one_smul]
  rw [H.power_on a s 1 x he, Real.one_rpow, Complex.ofReal_one, one_smul, opOneApp]

/-- Projection along the compact frame space gives joint continuity.
The eigenbasis selected by choice need not vary continuously. -/
theorem power_continuous (ch : Continuous (fun p : E × E => H.pair p.1 p.2))
    {X : Type*} [TopologicalSpace X] (a : X → Op E) (ca : Continuous a)
    (ha : ∀ x, Function.Injective (a x)) (s : X → ℝ) (cs : Continuous s) :
    Continuous (fun x => H.power (a x) (s x)) := by
  letI : CompactSpace (Frame H) := H.compact_frames ch
  have cb (i : Index E) : Continuous (fun p : X × Frame H => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ce (i : Index E) : Continuous (fun p : X × Frame H => a p.1 (p.2.val i)) :=
    (ca.comp continuous_fst).clm_apply (cb i)
  have cg (i : Index E) : Continuous (fun p : X × Frame H => H.gain (a p.1) p.2 i) :=
    Complex.continuous_re.comp (ch.comp ((ce i).prodMk (ce i)))
  have cp : Continuous (fun p : X × Frame H => H.gram (a p.1)) :=
    (H.dag.continuous.comp (ca.comp continuous_fst)).mul (ca.comp continuous_fst)
  let R : Set (X × Frame H) := {p | H.Diagonal (a p.1) p.2}
  have hr : IsClosed R := by
    change IsClosed {p : X × Frame H | ∀ i,
      H.gram (a p.1) (p.2.val i) = (H.gain (a p.1) p.2 i : ℂ) • p.2.val i}
    apply closed_all
    intro i
    exact isClosed_eq (cp.clm_apply (cb i))
      ((Complex.continuous_ofReal.comp (cg i)).smul (cb i))
  let z (p : X × Frame H) (i : Index E) : ℂ :=
    ((H.gain (a p.1) p.2 i ^ s p.1 : ℝ) : ℂ)
  have cz (i : Index E) : Continuous (fun p : X × Frame H => z p i) := by
    exact Complex.continuous_ofReal.comp
      (continuous_positive_power (fun p : X × Frame H => H.gain (a p.1) p.2 i)
        (fun p => s p.1) (cg i) (cs.comp continuous_fst)
        (fun p => H.gain_pos (a p.1) (ha p.1) p.2 i))
  have cv (v : E) : Continuous (fun x => H.power (a x) (s x) v) := by
    let g (p : X × Frame H) := ∑ i, (H.pair v (p.2.val i) * z p i) • p.2.val i
    refine descend R hr (fun x => H.gram_frame (a x))
      (fun x => H.power (a x) (s x) v) g ?_ ?_
    · refine continuous_sum Finset.univ
        (fun i (p : X × Frame H) => (H.pair v (p.2.val i) * z p i) • p.2.val i) ?_
      intro i
      exact ((ch.comp (continuous_const.prodMk (cb i))).mul (cz i)).smul (cb i)
    · intro p hp
      rw [H.power_by_frame (a p.1) p.2 hp (s p.1)]
      exact H.spec_apply p.2 _ v
  let f : X → (Index E → E) := fun x i => H.power (a x) (s x) (H.standard.val i)
  have cf : Continuous f := continuous_pi fun i => cv (H.standard.val i)
  have e : (H.assemble H.standard) ∘ f = (fun x => H.power (a x) (s x)) :=
    funext fun x => H.assemble_values H.standard (H.power (a x) (s x))
  rw [← e]
  exact (H.assemble H.standard).continuous.comp cf

/-- Brackets of eigenvectors have product eigenvalue. Real powers preserve
this product because the eigenvalues are positive. -/
theorem power_preserves (B : E →L[ℂ] Op E) (a : Op E) (ha : Function.Injective a)
    (hp : Preserves B (H.gram a)) (s : ℝ) : Preserves B (H.power a s) := by
  let b := H.basisFor a
  have hd : H.Diagonal a b := H.basisFor_eq a
  apply H.preserves_of_frame b
  intro i j
  have he : H.gram a (B (b.val i) (b.val j)) =
      ((H.gain a b i * H.gain a b j : ℝ) : ℂ) • B (b.val i) (b.val j) := by
    rw [hp (b.val i) (b.val j), hd i, hd j, map_smul B,
      smul_apply, map_smul (B (b.val i)), smul_smul, Complex.ofReal_mul]
  rw [H.power_on a s _ _ he, H.power_on a s _ _ (hd i), H.power_on a s _ _ (hd j),
    map_smul B, smul_apply, map_smul (B (b.val i)), smul_smul,
    Real.mul_rpow (H.gain_pos a ha b i).le (H.gain_pos a ha b j).le, Complex.ofReal_mul]

end Herm

/-- The hypotheses on the prescribed real Lie subalgebra. Unique
decomposition expresses the direct sum over the real numbers. -/
structure RealForm (B : E →L[ℂ] Op E) (U : Submodule ℝ E) : Prop where
  bracket : ∀ x ∈ U, ∀ y ∈ U, B x y ∈ U
  direct : ∀ z : E, ∃! p : U × U, z = p.1.val + Complex.I • p.2.val
  realPair : ∀ x ∈ U, ∀ y ∈ U, (kForm B x y).im = 0
  negative : ∀ x ∈ U, x ≠ 0 → (kForm B x x).re < 0

namespace RealForm

variable {B : E →L[ℂ] Op E} {U : Submodule ℝ E} (d : RealForm B U)

def parts (z : E) : U × U := (d.direct z).exists.choose

def reflection (z : E) : E := (d.parts z).1.val - Complex.I • (d.parts z).2.val

include d

theorem decompose (z : E) : ∃ x ∈ U, ∃ y ∈ U, z = x + Complex.I • y := by
  obtain ⟨p,hp⟩ := (d.direct z).exists
  exact ⟨p.1.val,p.1.property,p.2.val,p.2.property,hp⟩

theorem reflection_split (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    d.reflection (x + Complex.I • y) = x - Complex.I • y := by
  have e : d.parts (x + Complex.I • y) = (⟨x,hx⟩,⟨y,hy⟩) :=
    (d.direct (x + Complex.I • y)).unique
      (d.direct (x + Complex.I • y)).exists.choose_spec rfl
  unfold reflection
  rw [e]

theorem reflection_add (z w : E) : d.reflection (z + w) = d.reflection z + d.reflection w := by
  obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
  obtain ⟨a,ha,b,hb,rfl⟩ := d.decompose w
  have e : (x + Complex.I • y) + (a + Complex.I • b) =
      (x + a) + Complex.I • (y + b) := by
    rw [smul_add]
    abel
  rw [e, d.reflection_split _ (U.add_mem hx ha) _ (U.add_mem hy hb),
    d.reflection_split x hx y hy, d.reflection_split a ha b hb, smul_add]
  abel

theorem reflection_real (r : ℝ) (z : E) : d.reflection (r • z) = r • d.reflection z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
  rw [smul_add, smul_comm r Complex.I,
    d.reflection_split _ (U.smul_mem r hx) _ (U.smul_mem r hy),
    d.reflection_split x hx y hy, smul_sub, smul_comm r Complex.I]

def sigma : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := d.reflection
    map_add' := d.reflection_add
    map_smul' := d.reflection_real }

theorem sigma_split (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    d.sigma (x + Complex.I • y) = x - Complex.I • y := d.reflection_split x hx y hy

theorem sigma_mem (x : E) (hx : x ∈ U) : d.sigma x = x := by
  simpa using d.sigma_split x hx 0 U.zero_mem

theorem sigma_invol (z : E) : d.sigma (d.sigma z) = z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
  rw [d.sigma_split x hx y hy, sub_eq_add_neg, ← smul_neg,
    d.sigma_split x hx (-y) (U.neg_mem hy), smul_neg, sub_neg_eq_add]

theorem sigma_fixed (z : E) : d.sigma z = z ↔ z ∈ U := by
  refine ⟨?_,d.sigma_mem z⟩
  intro h
  obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
  rw [d.sigma_split x hx y hy] at h
  have e : (x + Complex.I • y) + (x + Complex.I • y) = x + x := by
    calc
      _ = (x - Complex.I • y) + (x + Complex.I • y) :=
        congrArg (fun v => v + (x + Complex.I • y)) h.symm
      _ = x + x := by abel
  have hh : (x + Complex.I • y) + (x + Complex.I • y) ∈ U := by
    rw [e]
    exact U.add_mem hx hx
  have hh' := U.smul_mem (2 : ℝ)⁻¹ hh
  rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] at hh'
  exact hh'

theorem sigma_I (z : E) : d.sigma (Complex.I • z) = -(Complex.I • d.sigma z) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_comm (Complex.I • x) (-y), d.sigma_split (-y) (U.neg_mem hy) x hx,
    d.sigma_split x hx y hy, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

theorem sigma_bracket (x y : E) : d.sigma (B x y) = B (d.sigma x) (d.sigma y) := by
  have aux (a : E) (ha : a ∈ U) (z : E) : d.sigma (B a z) = B a (d.sigma z) := by
    obtain ⟨c,hc,e,he,rfl⟩ := d.decompose z
    rw [map_add (B a), map_smul (B a), map_add d.sigma, d.sigma_I,
      d.sigma_mem _ (d.bracket a ha c hc), d.sigma_mem _ (d.bracket a ha e he),
      d.sigma_split c hc e he, map_sub (B a), map_smul (B a), sub_eq_add_neg]
  obtain ⟨a,ha,b,hb,rfl⟩ := d.decompose x
  rw [map_add B, add_apply, map_smul B, smul_apply,
    map_add d.sigma, d.sigma_I, aux a ha y, aux b hb y, d.sigma_split a ha b hb,
    map_sub B, sub_apply, map_smul B, smul_apply, sub_eq_add_neg]

theorem real_conj (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    conj (kForm B x y) = kForm B x y := by
  apply Complex.ext
  · simp
  · simp [d.realPair x hx y hy]

theorem conjugate_killing (x y : E) :
    conj (kForm B x y) = kForm B (d.sigma x) (d.sigma y) := by
  have aux (a : E) (ha : a ∈ U) (z : E) :
      conj (kForm B a z) = kForm B a (d.sigma z) := by
    obtain ⟨c,hc,e,he,rfl⟩ := d.decompose z
    rw [kaddR, ksmulR, map_add, map_mul, d.real_conj a ha c hc,
      Complex.conj_I, d.real_conj a ha e he, d.sigma_split c hc e he,
      ksubR, ksmulR, neg_mul, sub_eq_add_neg]
  obtain ⟨a,ha,b,hb,rfl⟩ := d.decompose x
  rw [kaddL, ksmulL, map_add, map_mul, aux a ha y, Complex.conj_I,
    aux b hb y, d.sigma_split a ha b hb, ksubL, ksmulL, neg_mul, sub_eq_add_neg]

theorem diagonal_killing (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    kForm B (x + Complex.I • y) (d.sigma (x + Complex.I • y)) =
      kForm B x x + kForm B y y := by
  rw [d.sigma_split x hx y hy, kaddL, ksmulL, ksubR, ksubR,
    ksmulR, ksmulR, ksym B y x, mul_sub, ← mul_assoc Complex.I Complex.I,
    Complex.I_mul_I, neg_one_mul]
  abel

/-- The positive definite Hermitian form prescribed by the real form. -/
def metric : Herm E where
  pair x y := -kForm B x (d.sigma y)
  add := by
    intro x y z
    rw [kaddL]
    abel
  smul := by
    intro c x y
    rw [ksmulL, mul_neg]
  symm := by
    intro x y
    rw [map_neg, d.conjugate_killing, d.sigma_invol, ksym]
  pos := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := d.decompose z
    rw [d.diagonal_killing x hx y hy, Complex.neg_re, Complex.add_re]
    have nonpos (v : E) (hv : v ∈ U) : (kForm B v v).re ≤ 0 := by
      by_cases h : v = 0
      · subst v
        simp [kForm]
      · exact (d.negative v hv h).le
    by_cases h : x = 0
    · have ny : y ≠ 0 := by
        intro e
        apply hz
        simp [h,e]
      linarith [nonpos x hx, d.negative y hy ny]
    · linarith [d.negative x hx h, nonpos y hy]

theorem metric_diagonal (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    d.metric.pair (x + Complex.I • y) (x + Complex.I • y) =
      -kForm B x x - kForm B y y := by
  change -kForm B (x + Complex.I • y) (d.sigma (x + Complex.I • y)) = _
  rw [d.diagonal_killing x hx y hy]
  abel

theorem metric_continuous : Continuous (fun p : E × E => d.metric.pair p.1 p.2) := by
  exact ((traceOp (E := E)).continuous.comp
    ((B.continuous.comp continuous_fst).mul
      (B.continuous.comp (d.sigma.continuous.comp continuous_snd)))).neg

/-- Killing invariance identifies the adjoint with conjugation of the inverse. -/
theorem adjoint_formula (T R : Op E) (ht : Preserves B T)
    (htr : T * R = 1) (hrt : R * T = 1) (x : E) :
    d.metric.dag T x = d.sigma (R (d.sigma x)) := by
  apply d.metric.ext_right
  intro y
  rw [← d.metric.dag_right]
  change -kForm B (T y) (d.sigma x) = -kForm B y (d.sigma (d.sigma (R (d.sigma x))))
  rw [d.sigma_invol]
  have e := k_invariant ht htr hrt y (R (d.sigma x))
  rw [← opMulApp T R, htr, opOneApp] at e
  exact congrArg Neg.neg e

theorem adjoint_preserves (T : Op E) (ht : T ∈ automorphisms B) :
    Preserves B (d.metric.dag T) := by
  obtain ⟨pt,R,pr,htr,hrt⟩ := ht
  have f := d.adjoint_formula T R pt htr hrt
  intro x y
  rw [f, f, f, d.sigma_bracket, pr (d.sigma x) (d.sigma y), d.sigma_bracket]

theorem adjoint_inner (hc : ∀ x y, B (B x y) = B x * B y - B y * B x) (x : E) :
    d.metric.dag (B x) = -B (d.sigma x) := by
  apply ContinuousLinearMap.ext
  intro y
  apply d.metric.ext_right
  intro z
  rw [← d.metric.dag_right, neg_apply]
  change -kForm B (B x z) (d.sigma y) = -kForm B z (d.sigma (-(B (d.sigma x) y)))
  rw [map_neg d.sigma, d.sigma_bracket, d.sigma_invol, knegR, neg_neg]
  have e := k_ad_invariant B hc x z (d.sigma y)
  calc
    -kForm B (B x z) (d.sigma y) = -kForm B (B x z) (d.sigma y) +
        (kForm B (B x z) (d.sigma y) + kForm B z (B x (d.sigma y))) := by
      rw [e, add_zero]
    _ = kForm B z (B x (d.sigma y)) := by abel

end RealForm

/-- The image of the prescribed real subalgebra under the adjoint map. -/
def adImage (B : E →L[ℂ] Op E) (U : Submodule ℝ E) : Submodule ℝ (Op E) :=
  U.map (B.restrictScalars ℝ).toLinearMap

def unitaryPart (B : E →L[ℂ] Op E) (H : Herm E) : Set (Op E) :=
  {a | a ∈ identityAut B ∧ H.dag a * a = 1}

/-- The real tangent space at the identity expressed using smooth curve germs. -/
def RealTangent (K : Set (Op E)) (D : Op E) : Prop :=
  ∃ c : ℝ → Op E, c 0 = 1 ∧ HasDerivAt c D 0 ∧ ContDiffAt ℝ ∞ c 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ K

private theorem skew_inner {B : E →L[ℂ] Op E} {U : Submodule ℝ E}
    (d : RealForm B U) (inj : Function.Injective B)
    (der : ∀ D, IsDerivation B D ↔ ∃! x, B x = D)
    (hc : ∀ x y, B (B x y) = B x * B y - B y * B x) (D : Op E) :
    (IsDerivation B D ∧ d.metric.dag D + D = 0) ↔ D ∈ adImage B U := by
  change (IsDerivation B D ∧ d.metric.dag D + D = 0) ↔ ∃ x ∈ U, B x = D
  constructor
  · rintro ⟨hd,hs⟩
    obtain ⟨x,hx,_⟩ := (der D).mp hd
    subst D
    rw [d.adjoint_inner hc, add_comm, ← sub_eq_add_neg] at hs
    have e : d.sigma x = x := inj (sub_eq_zero.mp hs).symm
    exact ⟨x,(d.sigma_fixed x).mp e,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(der _).mpr ⟨x,rfl,fun y e => inj e⟩,?_⟩
    rw [d.adjoint_inner hc, d.sigma_mem x hx, neg_add_cancel]

private theorem adjoint_component (B : E →L[ℂ] Op E) (H : Herm E)
    (hp : ∀ T ∈ automorphisms B, Preserves B (H.dag T))
    {a : Op E} (ha : a ∈ identityAut B) : H.dag a ∈ identityAut B := by
  obtain ⟨C,hc,sub,h1,hac⟩ := ha
  refine ⟨H.dag '' C,hc.image H.dag H.dag.continuous.continuousOn,?_,
    ⟨1,h1,H.dag_one⟩,⟨a,hac,rfl⟩⟩
  rintro _ ⟨T,ht,rfl⟩
  obtain ⟨pt,R,pr,htr,hrt⟩ := sub ht
  have hR : R ∈ automorphisms B := ⟨pr,T,pt,hrt,htr⟩
  refine ⟨hp T (sub ht),H.dag R,hp R hR,?_,?_⟩
  · rw [← H.dag_mul, hrt, H.dag_one]
  · rw [← H.dag_mul, htr, H.dag_one]

private theorem power_component (B : E →L[ℂ] Op E) (H : Herm E)
    (ch : Continuous (fun p : E × E => H.pair p.1 p.2))
    (hp : ∀ T ∈ automorphisms B, Preserves B (H.dag T))
    {a : Op E} (ha : a ∈ identityAut B) (s : ℝ) : H.power a s ∈ identityAut B := by
  have hi := aut_inj ha
  have hg : Preserves B (H.gram a) := pres_product (hp a (in_aut ha)) (in_aut ha).1
  have cc : Continuous (fun t : ℝ => H.power a t) :=
    H.power_continuous ch (fun _ : ℝ => a) continuous_const (fun _ => hi) id continuous_id
  refine component_curve B (H.power a) cc (H.power_zero a) (H.power_preserves B a hi hg) ?_ s
  intro t
  rw [H.power_mul a hi, neg_add_cancel, H.power_zero]

private theorem unit_right {B : E →L[ℂ] Op E} {H : Herm E} {a : Op E}
    (ha : a ∈ unitaryPart B H) : a * H.dag a = 1 := by
  obtain ⟨_,R,_,hr,_⟩ := in_aut ha.1
  rw [left_inverse_unique ha.2 hr]
  exact hr

private theorem unit_one (B : E →L[ℂ] Op E) (H : Herm E) :
    (1 : Op E) ∈ unitaryPart B H :=
  ⟨one_component B,by rw [H.dag_one, one_mul]⟩

private theorem unit_mul {B : E →L[ℂ] Op E} {H : Herm E} {a b : Op E}
    (ha : a ∈ unitaryPart B H) (hb : b ∈ unitaryPart B H) :
    a * b ∈ unitaryPart B H := by
  refine ⟨component_product ha.1 hb.1,?_⟩
  rw [H.dag_mul, mul_assoc, ← mul_assoc (H.dag a), ha.2, one_mul, hb.2]

private theorem unit_inv (B : E →L[ℂ] Op E) (H : Herm E)
    (hp : ∀ T ∈ automorphisms B, Preserves B (H.dag T))
    {a : Op E} (ha : a ∈ unitaryPart B H) : H.dag a ∈ unitaryPart B H := by
  refine ⟨adjoint_component B H hp ha.1,?_⟩
  rw [H.dag_dag]
  exact unit_right ha

private def sampleBracket (B : E →L[ℂ] Op E) (x : E) : Op E →L[ℝ] Op E :=
  let f : Op E →ₗ[ℂ] Op E := {
    toFun := fun T => B (T x)
    map_add' := fun T R => map_add B (T x) (R x)
    map_smul' := fun z T => map_smul B z (T x) }
  f.toContinuousLinearMap.restrictScalars ℝ

/-- Differentiate the bracket and unitary equations along a real curve. -/
private theorem tangent_equations (B : E →L[ℂ] Op E) (H : Herm E) (D : Op E)
    (h : RealTangent (unitaryPart B H) D) : IsDerivation B D ∧ H.dag D + D = 0 := by
  obtain ⟨c,h0,hc,_,hm⟩ := h
  constructor
  · intro x y
    have hl := product_deriv hc (hasDerivAt_const (0 : ℝ) (B x))
    have hs := (sampleBracket B x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have hr := product_deriv hs hc
    have ee : (fun t => sampleBracket B x (c t) * c t) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => c t * B x) := by
      filter_upwards [hm] with t ht
      exact (intertwine (in_aut ht.1).1 x).symm
    have e := (hl.congr_of_eventuallyEq ee).unique hr
    have ex : D * B x = sampleBracket B x D + sampleBracket B x 1 * D := by
      simpa only [Function.comp_apply, h0, mul_zero, add_zero, mul_one] using e
    exact DFunLike.congr_fun ex y
  · have hd := product_deriv (H.dag.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc) hc
    have ee : (fun _ : ℝ => (1 : Op E)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => H.dag (c t) * c t) := by
      filter_upwards [hm] with t ht
      exact ht.2.symm
    have e := (hd.congr_of_eventuallyEq ee).unique (hasDerivAt_const (0 : ℝ) (1 : Op E))
    simpa only [Function.comp_apply, h0, H.dag_one, one_mul, mul_one] using e

private theorem line_deriv {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (v : R) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h : HasDerivAt L (L 1) 0 := L.hasFDerivAt.hasDerivAt
  have e : L 1 = v := one_smul ℝ v
  rw [e] at h
  exact h

private theorem exp_line_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
  have h := Complex.hasDerivAt_exp 0
  rw [Complex.exp_zero] at h
  have hd : HasFDerivAt Complex.exp ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ)) 0 :=
    h.hasFDerivAt
  have e : (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) =
      ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro x
    exact mul_one x
  rw [e] at hd
  have hr : HasFDerivAt Complex.exp (ContinuousLinearMap.id ℝ ℂ) ((0 : ℝ) • z) := by
    rw [zero_smul]
    exact hd.restrictScalars ℝ
  have hc := hr.comp_hasDerivAt (0 : ℝ) (line_deriv z)
  exact hc

/-- Exponentiate a skew-adjoint derivation by diagonalizing iD. The
additive eigenvalue equation for a derivation becomes the multiplicative
eigenvalue equation for an automorphism. -/
private theorem exponentiate (B : E →L[ℂ] Op E) (H : Herm E) (D : Op E)
    (hd : IsDerivation B D) (hs : H.dag D + D = 0) :
    ∃ c : ℝ → Op E, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧ HasDerivAt c D 0 ∧
      ∀ t, c t ∈ unitaryPart B H := by
  have hn : H.dag D = -D := by
    rw [← sub_eq_zero, sub_neg_eq_add]
    exact hs
  have hi : H.dag (Complex.I • D) = Complex.I • D := by
    rw [H.dag_smul, Complex.conj_I, hn, neg_smul, smul_neg, neg_neg]
  obtain ⟨b,l,hl⟩ := H.self_diagonal (Complex.I • D) hi
  let r (i : Index E) : ℂ := -Complex.I * (l i : ℂ)
  have ev (i : Index E) : D (b.val i) = r i • b.val i := by
    calc
      _ = (-Complex.I) • ((Complex.I • D : Op E) (b.val i)) := by
        rw [smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = r i • b.val i := by rw [hl i, smul_smul]
  let w (t : ℝ) (i : Index E) := Complex.exp (t • r i)
  let c (t : ℝ) := H.spec b (w t)
  have cexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have cw : ContDiff ℝ ∞ w := by
    apply contDiff_pi.mpr
    intro i
    exact cexp.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (r i)).contDiff
  have dw : HasDerivAt w r 0 := by
    have hw : HasDerivAt w (fderiv ℝ w 0 1) 0 :=
      (cw.differentiable (by simp) 0).hasFDerivAt.hasDerivAt
    have e : fderiv ℝ w 0 1 = r := by
      funext i
      let evl : (Index E → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
        toFun := fun x => x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      exact (evl.hasFDerivAt.comp_hasDerivAt 0 hw).unique (exp_line_deriv (r i))
    rw [e] at hw
    exact hw
  have cc : ContDiff ℝ ∞ c := ((H.spec b).restrictScalars ℝ).contDiff.comp cw
  have dc : HasDerivAt c (H.spec b r) 0 :=
    ((H.spec b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dw
  rw [H.spec_eq b D r ev] at dc
  have c0 : c 0 = 1 := by
    apply H.op_ext b
    intro i
    change H.spec b (w 0) (b.val i) = (1 : Op E) (b.val i)
    rw [H.spec_basis, opOneApp]
    simp [w]
  have cm (s t : ℝ) : c s * c t = c (s + t) := by
    apply H.op_ext b
    intro i
    change H.spec b (w s) (H.spec b (w t) (b.val i)) = H.spec b (w (s + t)) (b.val i)
    rw [H.spec_basis, map_smul, H.spec_basis, H.spec_basis, smul_smul]
    have e : w t i * w s i = w (s + t) i := by
      simp only [w, add_smul, Complex.exp_add]
      exact mul_comm _ _
    rw [e]
  have ci (t : ℝ) : c (-t) * c t = 1 := by rw [cm, neg_add_cancel, c0]
  have cp (t : ℝ) : Preserves B (c t) := by
    apply H.preserves_of_frame b
    intro i j
    have e : D (B (b.val i) (b.val j)) =
        (r i + r j) • B (b.val i) (b.val j) := by
      rw [hd (b.val i) (b.val j), ev i, ev j, map_smul B,
        smul_apply, map_smul (B (b.val i)), add_smul]
    change H.spec b (w t) (B (b.val i) (b.val j)) =
      B (H.spec b (w t) (b.val i)) (H.spec b (w t) (b.val j))
    rw [H.spec_basis, H.spec_basis, map_smul B, smul_apply,
      map_smul (B (b.val i)), smul_smul]
    refine H.eigen_action b D r ev e (w t) _ ?_
    intro k hk
    simp only [w, hk, smul_add, Complex.exp_add]
  have ca (t : ℝ) : H.dag (c t) = c (-t) := by
    change H.dag (H.spec b (w t)) = H.spec b (w (-t))
    rw [H.dag_spec]
    apply congrArg (H.spec b)
    funext i
    have he : conj (r i) = -r i := by simp [r, neg_mul]
    change conj (Complex.exp (t • r i)) = Complex.exp ((-t) • r i)
    rw [neg_smul, Complex.real_smul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, he, mul_neg]
  refine ⟨c,cc,c0,dc,?_⟩
  intro t
  exact ⟨component_curve B c cc.continuous c0 cp ci t,by rw [ca, ci]⟩

private theorem real_tangent_iff (B : E →L[ℂ] Op E) (H : Herm E) (D : Op E) :
    RealTangent (unitaryPart B H) D ↔ IsDerivation B D ∧ H.dag D + D = 0 := by
  refine ⟨tangent_equations B H D,?_⟩
  rintro ⟨hd,hs⟩
  obtain ⟨c,cc,h0,dc,hm⟩ := exponentiate B H D hd hs
  exact ⟨c,h0,dc,cc.contDiffAt,Filter.Eventually.of_forall hm⟩

/-- Products of smooth curves with prescribed velocities provide a smooth
parametrization whose derivative is the inclusion of the tangent space. -/
private theorem smooth_patch (K : Set (Op E)) (V : Submodule ℝ (Op E))
    (h1 : (1 : Op E) ∈ K) (hm : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K)
    (arcs : ∀ D ∈ V, ∃ c : ℝ → Op E, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧
      HasDerivAt c D 0 ∧ ∀ t, c t ∈ K) :
    ∃ ψ : V → Op E, ContDiff ℝ ∞ ψ ∧ ψ 0 = 1 ∧
      HasFDerivAt ψ V.subtype.toContinuousLinearMap 0 ∧ ∀ x, ψ x ∈ K := by
  classical
  let b := Module.finBasis ℝ V
  let q (i : Fin (Module.finrank ℝ V)) := (b.coord i).toContinuousLinearMap
  have aux (s : Finset (Fin (Module.finrank ℝ V))) :
      ∃ ψ : V → Op E, ContDiff ℝ ∞ ψ ∧ ψ 0 = 1 ∧ (∀ x, ψ x ∈ K) ∧
        ∀ x, HasDerivAt (fun t : ℝ => ψ (t • x))
          (∑ i ∈ s, q i x • (b i).val) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,contDiff_const,rfl,fun _ => h1,?_⟩
      intro x
      simpa only [Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (1 : Op E)
    | @insert i s hi ih =>
      obtain ⟨ψ,cp,p0,mp,dp⟩ := ih
      obtain ⟨γ,cg,g0,dg,mg⟩ := arcs (b i).val (b i).property
      have cs := smooth_product (cg.comp (q i).contDiff) cp
      refine ⟨fun x => γ (q i x) * ψ x,cs,?_,fun x => hm _ (mg _) _ (mp x),?_⟩
      · change γ (q i 0) * ψ 0 = 1
        rw [map_zero, g0, p0, one_mul]
      · intro x
        have dg' : HasFDerivAt γ
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i).val)
            (q i ((0 : ℝ) • x)) := by
          rw [zero_smul, map_zero]
          exact dg.hasFDerivAt
        have dq := (q i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_deriv x)
        have chain := dg'.comp_hasDerivAt (0 : ℝ) dq
        have dl : HasDerivAt (fun t : ℝ => γ (q i (t • x)))
            (q i x • (b i).val) 0 := chain
        have du := product_deriv dl (dp x)
        simp only [zero_smul, map_zero, g0, p0, one_mul, mul_one] at du
        rw [Finset.sum_insert hi]
        exact du
  obtain ⟨ψ,cp,p0,mp,dp⟩ := aux Finset.univ
  have hd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
    (cp.differentiable (by simp) 0).hasFDerivAt
  have e : fderiv ℝ ψ 0 = V.subtype.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have hdx : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • x) := by
      rw [zero_smul]
      exact hd
    refine ((hdx.comp_hasDerivAt 0 (line_deriv x)).unique (dp x)).trans ?_
    have he := congrArg (fun y : V => V.subtype y) (b.sum_repr x)
    simp only [map_sum, map_smul] at he
    exact he
  rw [e] at hd
  exact ⟨ψ,cp,p0,hd,mp⟩

end RealOperators

section Charts

private theorem retraction_linear {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] (V : Submodule ℝ R) :
    ∃ p : R →L[ℝ] V, ∀ v : V, p v.val = v := by
  have hi : Function.Injective V.subtype := fun _ _ h => Subtype.ext h
  have hk : LinearMap.ker V.subtype = ⊥ := LinearMap.ker_eq_bot.mpr hi
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective V.subtype hk
  refine ⟨p.toContinuousLinearMap,?_⟩
  intro v
  change p (V.subtype v) = v
  exact DFunLike.congr_fun hp v

/-- The inverse function theorem provides the ambient chart. -/
private theorem regular_chart {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] (f : R → R) (L : R ≃L[ℝ] R) (cf : ContDiff ℝ ∞ f)
    (df : HasFDerivAt f (L : R →L[ℝ] R) 0) :
    ∃ e : OpenPartialHomeomorph R R, 0 ∈ e.source ∧ (e : R → R) = f ∧
      ContDiffAt ℝ ∞ e.symm (f 0) := by
  have hs : HasStrictFDerivAt f (L : R →L[ℝ] R) 0 :=
    cf.contDiffAt.hasStrictFDerivAt df (by simp)
  let e := hs.toOpenPartialHomeomorph f
  have he : (0 : R) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e,he,rfl,?_⟩
  have cd : ContDiffAt ℝ ∞ e (e.symm (e 0)) := cf.contDiffAt
  have dd : HasFDerivAt e (L : R →L[ℝ] R) (e.symm (e 0)) := by
    rw [e.left_inv he]
    exact df
  exact e.contDiffAt_symm (e.map_source he) dd cd

end Charts

section Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [SMulCommClass ℝ ℂ E] [SMulCommClass ℂ ℝ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ (Op E)]

/-- A projection onto the linearized solution space separates nearby
solutions. The normalized difference of two solutions satisfies secant
equations. At the identity the equations force this difference into V,
where its projection vanishes. Compactness excludes such differences
in a neighborhood of the identity. -/
private theorem local_separation (B : E →L[ℂ] Op E) (H : Herm E)
    (V : Submodule ℝ (Op E))
    (crit : ∀ D, (IsDerivation B D ∧ H.dag D + D = 0) ↔ D ∈ V)
    (p : Op E →L[ℝ] V) (hp : ∀ v : V, p v.val = v) :
    ∀ᶠ q : Op E × Op E in 𝓝 (1,1),
      q.1 ∈ unitaryPart B H → q.2 ∈ unitaryPart B H →
      p q.1 = p q.2 → q.1 = q.2 := by
  letI : ProperSpace (Op E) := FiniteDimensional.proper ℝ (Op E)
  let S := Metric.sphere (0 : Op E) 1
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let C : Set ((Op E × Op E) × ↥S) :=
    {z | p z.2.val = 0} ∩
    ({z | H.dag z.2.val * z.1.1 + H.dag z.1.2 * z.2.val = 0} ∩
     {z | ∀ x : E, z.2.val * B x =
       sampleBracket B x z.2.val * z.1.1 + sampleBracket B x z.1.2 * z.2.val})
  have cd : Continuous (fun z : (Op E × Op E) × ↥S => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ca : Continuous (fun z : (Op E × Op E) × ↥S => z.1.1) :=
    continuous_fst.comp continuous_fst
  have cb : Continuous (fun z : (Op E × Op E) × ↥S => z.1.2) :=
    continuous_snd.comp continuous_fst
  have hc : IsClosed C := by
    refine (isClosed_eq (p.continuous.comp cd) continuous_const).inter
      ((isClosed_eq (((H.dag.continuous.comp cd).mul ca).add
        ((H.dag.continuous.comp cb).mul cd)) continuous_const).inter ?_)
    apply closed_all
    intro x
    exact isClosed_eq (cd.mul continuous_const)
      ((((sampleBracket B x).continuous.comp cd).mul ca).add
        (((sampleBracket B x).continuous.comp cb).mul cd))
  have h0 : ((1,1) : Op E × Op E) ∉ Prod.fst '' C := by
    rintro ⟨⟨q,d⟩,hz,he⟩
    change q = (1,1) at he
    subst q
    obtain ⟨hp0,hs,hb⟩ := hz
    have skew : H.dag d.val + d.val = 0 := by
      change H.dag d.val * 1 + H.dag 1 * d.val = 0 at hs
      simpa only [mul_one, H.dag_one, one_mul] using hs
    have der : IsDerivation B d.val := by
      intro x y
      have e : d.val * B x = B (d.val x) * 1 + B x * d.val := hb x
      rw [mul_one] at e
      exact DFunLike.congr_fun e y
    have hv := (crit d.val).mp ⟨der,skew⟩
    have e : (⟨d.val,hv⟩ : V) = 0 := (hp ⟨d.val,hv⟩).symm.trans hp0
    have ed : d.val = 0 := congrArg (fun v : V => v.val) e
    have hn : d.val ∈ Metric.sphere (0 : Op E) 1 := d.property
    rw [Metric.mem_sphere, dist_zero_right, ed, norm_zero] at hn
    exact zero_ne_one hn
  have hn : (Prod.fst '' C)ᶜ ∈ 𝓝 ((1,1) : Op E × Op E) :=
    (isClosedMap_fst_of_compactSpace C hc).isOpen_compl.mem_nhds h0
  filter_upwards [hn] with q hq
  intro h1 h2 he
  by_contra hne
  let D := q.1 - q.2
  let r := ‖D‖⁻¹
  have hd : D ≠ 0 := sub_ne_zero.mpr hne
  have hnorm : r • D ∈ S := by
    change ‖D‖⁻¹ • D ∈ Metric.sphere (0 : Op E) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg D)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  apply hq
  refine ⟨(q,⟨r • D,hnorm⟩),⟨?_,?_,?_⟩,rfl⟩
  · change p (r • (q.1 - q.2)) = 0
    rw [map_smul, map_sub, he, sub_self, smul_zero]
  · change H.dag (r • D) * q.1 + H.dag q.2 * (r • D) = 0
    have h : H.dag D * q.1 + H.dag q.2 * D = 0 := by
      unfold D
      rw [map_sub, sub_mul, mul_sub, h1.2, h2.2]
      abel
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]
  · intro x
    change (r • D) * B x = sampleBracket B x (r • D) * q.1 +
      sampleBracket B x q.2 * (r • D)
    have h : D * B x = sampleBracket B x D * q.1 + sampleBracket B x q.2 * D := by
      change (q.1 - q.2) * B x = B ((q.1 - q.2) x) * q.1 + B (q.2 x) * (q.1 - q.2)
      rw [sub_mul, intertwine (in_aut h1.1).1, intertwine (in_aut h2.1).1,
        sub_apply, map_sub B, sub_mul, mul_sub]
      abel
    rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_add, h]

private theorem straightening_at_one (B : E →L[ℂ] Op E) (H : Herm E)
    (V : Submodule ℝ (Op E))
    (crit : ∀ D, (IsDerivation B D ∧ H.dag D + D = 0) ↔ D ∈ V) :
    ∃ f : Op E → Op E, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧
      HasFDerivAt f (ContinuousLinearMap.id ℝ (Op E)) 0 ∧
      ∀ᶠ x in 𝓝 (0 : Op E), f x ∈ unitaryPart B H ↔ x ∈ V := by
  have arcs : ∀ D ∈ V, ∃ c : ℝ → Op E, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧
      HasDerivAt c D 0 ∧ ∀ t, c t ∈ unitaryPart B H := by
    intro D hD
    obtain ⟨hd,hs⟩ := (crit D).mpr hD
    exact exponentiate B H D hd hs
  obtain ⟨ψ,cψ,hψ,dψ,mψ⟩ := smooth_patch (unitaryPart B H) V (unit_one B H)
    (fun _ ha _ hb => unit_mul ha hb) arcs
  obtain ⟨p,hp⟩ := retraction_linear V
  let j := V.subtype.toContinuousLinearMap
  let f (x : Op E) := ψ (p x) + (x - j (p x))
  have cf : ContDiff ℝ ∞ f := (cψ.comp p.contDiff).add
    (contDiff_id.sub (j.contDiff.comp p.contDiff))
  have f0 : f 0 = 1 := by simp [f,hψ]
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ (Op E)) 0 := by
    have dψ' : HasFDerivAt ψ j (p 0) := by
      rw [map_zero]
      exact dψ
    have hfirst := dψ'.comp (0 : Op E) p.hasFDerivAt
    have hsecond := (hasFDerivAt_id (𝕜 := ℝ) (0 : Op E)).sub
      (j.hasFDerivAt.comp (0 : Op E) p.hasFDerivAt)
    have h : HasFDerivAt f
        (j.comp p + (ContinuousLinearMap.id ℝ (Op E) - j.comp p)) 0 :=
      hfirst.add hsecond
    have he : j.comp p + (ContinuousLinearMap.id ℝ (Op E) - j.comp p) =
        ContinuousLinearMap.id ℝ (Op E) := by abel
    rw [he] at h
    exact h
  refine ⟨f,cf,f0,df,?_⟩
  have ct : Continuous (fun x => (f x,ψ (p x))) :=
    cf.continuous.prodMk (cψ.continuous.comp p.continuous)
  have ht : Tendsto (fun x => (f x,ψ (p x))) (𝓝 (0 : Op E)) (𝓝 (1,1)) := by
    simpa only [f0,map_zero,hψ] using ct.tendsto (0 : Op E)
  filter_upwards [ht.eventually (local_separation B H V crit p hp)] with x hx
  constructor
  · intro hf
    have ep : p (f x) = p (ψ (p x)) := by
      change p (ψ (p x) + (x - (p x).val)) = p (ψ (p x))
      rw [map_add, map_sub, hp, sub_self, add_zero]
    have e : f x = ψ (p x) := hx hf (mψ (p x)) ep
    have he : x - (p x).val = 0 :=
      add_left_cancel (show ψ (p x) + (x - (p x).val) = ψ (p x) + 0 from
        e.trans (add_zero _).symm)
    rw [sub_eq_zero.mp he]
    exact (p x).property
  · intro hv
    have e : p x = ⟨x,hv⟩ := hp ⟨x,hv⟩
    change ψ (p x) + (x - (p x).val) ∈ unitaryPart B H
    rw [e]
    change ψ ⟨x,hv⟩ + (x - x) ∈ unitaryPart B H
    rw [sub_self, add_zero]
    exact mψ ⟨x,hv⟩

/-- The embedded real Lie subgroup condition in endomorphism coordinates.
K is relatively closed in A and is the image of a subgroup of the units.
The group operations have smooth ambient extensions. At every point an
ambient chart with invertible derivative and smooth inverse locally
identifies K with the real linear subspace V. -/
def ClosedRealLieSubgroup (A K : Set (Op E)) (V : Submodule ℝ (Op E)) : Prop :=
  K ⊆ A ∧ IsClosed {a : ↥A | a.val ∈ K} ∧
  (∃ L : Subgroup (Op E)ˣ, ∀ a : Op E, a ∈ K ↔ ∃ g ∈ L, (g : Op E) = a) ∧
  ContDiff ℝ ∞ (fun q : Op E × Op E => q.1 * q.2) ∧
  (∃ j : Op E → Op E, ContDiff ℝ ∞ j ∧
    ∀ a ∈ K, j a ∈ K ∧ j a * a = 1 ∧ a * j a = 1) ∧
  ∀ a ∈ K, ∃ (e : OpenPartialHomeomorph (Op E) (Op E)) (L : Op E ≃L[ℝ] Op E),
    0 ∈ e.source ∧ e 0 = a ∧ ContDiff ℝ ∞ e ∧
    HasFDerivAt e (L : Op E →L[ℝ] Op E) 0 ∧ ContDiffAt ℝ ∞ e.symm a ∧
    ∀ᶠ x in 𝓝 (0 : Op E), e x ∈ K ↔ x ∈ V

private theorem closed_real_subgroup (B : E →L[ℂ] Op E) (H : Herm E)
    (V : Submodule ℝ (Op E))
    (hp : ∀ T ∈ automorphisms B, Preserves B (H.dag T))
    (crit : ∀ D, (IsDerivation B D ∧ H.dag D + D = 0) ↔ D ∈ V) :
    ClosedRealLieSubgroup (identityAut B) (unitaryPart B H) V := by
  letI : CompleteSpace (Op E) := FiniteDimensional.completeSpace ℝ (Op E)
  have cm : ContDiff ℝ ∞ (fun q : Op E × Op E => q.1 * q.2) :=
    smooth_product (E := E) (X := Op E × Op E) contDiff_fst contDiff_snd
  refine ⟨fun _ h => h.1,?_,?_,cm,
    ⟨H.dag,H.dag.contDiff,fun _ ha => ⟨unit_inv B H hp ha,ha.2,unit_right ha⟩⟩,?_⟩
  · have e : {a : ↥(identityAut B) | a.val ∈ unitaryPart B H} =
        {a : ↥(identityAut B) | H.dag a.val * a.val = 1} := by
      apply Set.ext
      intro a
      exact ⟨fun h => h.2,fun h => ⟨a.property,h⟩⟩
    rw [e]
    exact isClosed_eq ((H.dag.continuous.comp continuous_subtype_val).mul
      continuous_subtype_val) continuous_const
  · let L : Subgroup (Op E)ˣ := {
      carrier := {g | (g : Op E) ∈ unitaryPart B H}
      one_mem' := unit_one B H
      mul_mem' := by
        intro a b ha hb
        change (a : Op E) ∈ unitaryPart B H at ha
        change (b : Op E) ∈ unitaryPart B H at hb
        change (a : Op E) * (b : Op E) ∈ unitaryPart B H
        exact unit_mul ha hb
      inv_mem' := by
        intro g hg
        change (g : Op E) ∈ unitaryPart B H at hg
        change g.inv ∈ unitaryPart B H
        rw [← left_inverse_unique hg.2 g.val_inv]
        exact unit_inv B H hp hg }
    refine ⟨L,?_⟩
    intro a
    constructor
    · intro ha
      let g : (Op E)ˣ := ⟨a,H.dag a,unit_right ha,ha.2⟩
      exact ⟨g,ha,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg
  · obtain ⟨f,cf,f0,df,hf⟩ := straightening_at_one B H V crit
    intro a ha
    let L : Op E ≃L[ℝ] Op E := {
      toFun := fun T => a * T
      invFun := fun T => H.dag a * T
      map_add' := fun T R => mul_add a T R
      map_smul' := fun r T => op_mul_real_smul a r T
      left_inv := by
        intro T
        change H.dag a * (a * T) = T
        rw [← mul_assoc, ha.2, one_mul]
      right_inv := by
        intro T
        change a * (H.dag a * T) = T
        rw [← mul_assoc, unit_right ha, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
    let g := L ∘ f
    have cg : ContDiff ℝ ∞ g := L.toContinuousLinearMap.contDiff.comp cf
    have g0 : g 0 = a := by
      change a * f 0 = a
      rw [f0, mul_one]
    have dg : HasFDerivAt g (L : Op E →L[ℝ] Op E) 0 := by
      have h : HasFDerivAt g
          (L.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Op E))) 0 :=
        L.toContinuousLinearMap.hasFDerivAt.comp (0 : Op E) df
      have e : L.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Op E)) =
          L.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro T
        rfl
      rw [e] at h
      exact h
    obtain ⟨e,he,eg,ce⟩ := regular_chart g L cg dg
    refine ⟨e,L,he,?_,?_,?_,?_,?_⟩
    · rw [eg]
      exact g0
    · rw [eg]
      exact cg
    · rw [eg]
      exact dg
    · rw [← g0]
      exact ce
    · filter_upwards [hf] with x hx
      rw [eg]
      change a * f x ∈ unitaryPart B H ↔ x ∈ V
      constructor
      · intro h
        apply hx.mp
        have h' := unit_mul (unit_inv B H hp ha) h
        rwa [← mul_assoc, ha.2, one_mul] at h'
      · intro h
        exact unit_mul ha (hx.mpr h)

abbrev Time := ↥(Set.Icc (0 : ℝ) 1)

def startTime : Time := ⟨0,le_rfl,zero_le_one⟩
def endTime : Time := ⟨1,zero_le_one,le_rfl⟩

/-- A strong deformation retraction in ambient coordinates. Membership
restricts the codomain of the homotopy to A at every time. -/
def StrongDeformation (A K : Set (Op E)) (F : ↥A → Time → Op E) : Prop :=
  K ⊆ A ∧ Continuous (fun q : ↥A × Time => F q.1 q.2) ∧
  (∀ (a : ↥A) (t : Time), F a t ∈ A) ∧
  (∀ a : ↥A, F a startTime = a.val) ∧
  (∀ a : ↥A, F a endTime ∈ K) ∧
  (∀ a : ↥A, a.val ∈ K → ∀ t : Time, F a t = a.val)

private theorem polar_homotopy (B : E →L[ℂ] Op E) (H : Herm E)
    (ch : Continuous (fun p : E × E => H.pair p.1 p.2))
    (hp : ∀ T ∈ automorphisms B, Preserves B (H.dag T)) :
    StrongDeformation (identityAut B) (unitaryPart B H)
      (fun a t => a.val * H.power a.val (-t.val / 2)) := by
  refine ⟨fun _ h => h.1,?_,?_,?_,?_,?_⟩
  · let a : ↥(identityAut B) × Time → Op E := fun q => q.1.val
    let s : ↥(identityAut B) × Time → ℝ := fun q => -q.2.val / 2
    have ca : Continuous a := continuous_subtype_val.comp continuous_fst
    have cs : Continuous s :=
      (continuous_subtype_val.comp continuous_snd).neg.div_const (2 : ℝ)
    exact ca.mul (H.power_continuous ch a ca (fun q => aut_inj q.1.property) s cs)
  · intro a t
    exact component_product a.property (power_component B H ch hp a.property _)
  · intro a
    change a.val * H.power a.val (-(0 : ℝ) / 2) = a.val
    rw [neg_zero, zero_div, H.power_zero, mul_one]
  · intro a
    let s := -(1 : ℝ) / 2
    have hi := aut_inj a.property
    refine ⟨component_product a.property (power_component B H ch hp a.property s),?_⟩
    change H.dag (a.val * H.power a.val s) * (a.val * H.power a.val s) = 1
    rw [H.dag_mul, H.power_self, mul_assoc, ← mul_assoc (H.dag a.val)]
    change H.power a.val s * (H.gram a.val * H.power a.val s) = 1
    rw [← H.power_one a.val, H.power_mul a.val hi, H.power_mul a.val hi,
      show s + (1 + s) = 0 by norm_num [s], H.power_zero]
  · intro a ha t
    change a.val * H.power a.val (-t.val / 2) = a.val
    rw [H.power_unit a.val ha.2, mul_one]

/-- All operators act on the original complex model space. The spectral
action specifies the real powers appearing in the polar deformation.
The last three clauses give the closed embedded real Lie subgroup, its
real Lie algebra, and the strong deformation retraction. -/
def PolarConclusion (B : E →L[ℂ] Op E) (U : Submodule ℝ E) : Prop :=
  ∃ (σ : E →L[ℝ] E) (H : Herm E),
    (∀ x ∈ U, ∀ y ∈ U, σ (x + Complex.I • y) = x - Complex.I • y) ∧
    (∀ x, σ x = x ↔ x ∈ U) ∧
    (∀ x, σ (σ x) = x) ∧
    (∀ x, σ (Complex.I • x) = -(Complex.I • σ x)) ∧
    (∀ x y, σ (B x y) = B (σ x) (σ y)) ∧
    (∀ x y, H.pair x y = -kForm B x (σ y)) ∧
    (∀ x ∈ U, ∀ y ∈ U, H.pair (x + Complex.I • y) (x + Complex.I • y) =
      -kForm B x x - kForm B y y) ∧
    (∀ x y, conj (H.pair x y) = H.pair y x) ∧
    (∀ x, x ≠ 0 → 0 < (H.pair x x).re) ∧
    Continuous (fun p : E × E => H.pair p.1 p.2) ∧
    (∀ (T : Op E) (x y : E), H.pair (T x) y = H.pair x (H.dag T y)) ∧
    (∀ a ∈ identityAut B, ∀ R : Op E, a * R = 1 → R * a = 1 →
      ∀ x, H.dag a x = σ (R (σ x))) ∧
    (∀ x, H.dag (B x) = -B (σ x)) ∧
    (∀ a ∈ identityAut B, H.gram a ∈ identityAut B ∧
      H.dag (H.gram a) = H.gram a ∧
      (∀ x, x ≠ 0 → 0 < (H.pair (H.gram a x) x).re) ∧
      (∀ s r : ℝ, ∀ x, H.gram a x = (r : ℂ) • x →
        H.power a s x = ((r ^ s : ℝ) : ℂ) • x) ∧
      ∀ s : ℝ, H.power a s ∈ identityAut B) ∧
    ClosedRealLieSubgroup (identityAut B) (unitaryPart B H) (adImage B U) ∧
    (∀ D, RealTangent (unitaryPart B H) D ↔ ∃ x ∈ U, B x = D) ∧
    StrongDeformation (identityAut B) (unitaryPart B H)
      (fun a t => a.val * H.power a.val (-t.val / 2))

private theorem assemble_polar {B : E →L[ℂ] Op E} {U : Submodule ℝ E}
    (d : RealForm B U) (inj : Function.Injective B)
    (der : ∀ D, IsDerivation B D ↔ ∃! x, B x = D)
    (hc : ∀ x y, B (B x y) = B x * B y - B y * B x) : PolarConclusion B U := by
  have crit := skew_inner d inj der hc
  refine ⟨d.sigma,d.metric,d.sigma_split,d.sigma_fixed,d.sigma_invol,d.sigma_I,
    d.sigma_bracket,fun _ _ => rfl,d.metric_diagonal,d.metric.symm,d.metric.pos,
    d.metric_continuous,d.metric.dag_right,?_,d.adjoint_inner hc,?_,
    closed_real_subgroup B d.metric (adImage B U) d.adjoint_preserves crit,?_,
    polar_homotopy B d.metric d.metric_continuous d.adjoint_preserves⟩
  · intro a ha R har hra
    exact d.adjoint_formula a R (in_aut ha).1 har hra
  · intro a ha
    exact ⟨component_product (adjoint_component B d.metric d.adjoint_preserves ha) ha,
      d.metric.gram_self a,d.metric.gram_positive a (aut_inj ha),
      d.metric.power_on a,power_component B d.metric d.metric_continuous
        d.adjoint_preserves ha⟩
  · intro D
    exact (real_tangent_iff B d.metric D).trans (crit D)

end Subgroup

/-- Polar deformation for every prescribed compact real form of the Lie
algebra of a connected complex semisimple Lie group. The bracket B is
the actual adjoint Lie algebra map from the adjoint covering theorem.
Restriction of scalars gives the complex model its underlying real vector
space. The universal quantifier over U allows any prescribed real form. -/
theorem polarRetractionOfCompactRealForm
    (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (hs : SemisimpleAtIdentity G) :
    letI : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
    letI : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
      rw [Complex.real_smul]
      exact mul_smul (r : ℂ) z x⟩
    letI : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
    letI : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
    letI : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
    letI : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
    ∃ B : G.model →L[ℂ] Op G.model,
      (∀ x y : GroupLieAlgebra 𝓘(ℂ,G.model) G.carrier, B x y = ⁅x,y⁆) ∧
      ∀ U : Submodule ℝ G.model, RealForm B U → PolarConclusion B U := by
  letI : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
  letI : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) z x⟩
  letI : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
  letI : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
  letI : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  letI : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
  obtain ⟨_,B,_,hb,_,_,_,_,_,_,inj,_,der,hc⟩ := adjointCovering G hs
  exact ⟨B,hb,fun _ d => assemble_polar d inj der hc⟩

end NzLean.Algebra.CompactFormPolarRetraction

end
