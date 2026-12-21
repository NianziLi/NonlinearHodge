import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NzLean.Foundations.VerticalTypeProjection

/- Li–Sheng, arXiv:2602.13838v3, §2, line 434. This is the vertical
   splitting used in the discussion of dbar-operators and in the local
   product decomposition of the quotient tangent bundle.

   ComplexFiberBundleOver.locallyTrivial gives SmoothTrivialization on
   the entire inverse image of each base open. Its source_eq, target_eq,
   and over_base fields identify f with first projection on U × Y.
   Differentiating the two smooth coordinate changes identifies the
   real differential kernel locally with the second factor of the
   product tangent. The definition below uses the real mfderiv itself,
   which is also the differential used by Definition21.verticalSpace.

   In the imported complexification convention the positive projector
   (id - i J^C)/2 sends (r,t) to (k,-Jk), with k = (r + Jt)/2.
   The other component is (r-k,J(r-k)). SmoothComplexAt tests sections
   in actual tangent charts. In a product frame of the complexified
   vertical kernel, applying either component to the frame sections
   gives smooth columns. The two conjugate images have equal, locally
   constant rank by the direct sum. Columns independent at a point
   therefore give local smooth frames for the two image subbundles.
   In these frames the section criterion expresses smoothness of the
   bundle maps, including the inverse given by addition. -/

universe u v w z

section Complexification

variable {E D : Type u} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup D] [Module ℝ D]

private def complexify (p : E →ₗ[ℝ] D) : CVec E →ₗ[ℂ] CVec D where
  toFun := cMap p
  map_add' a b := by
    apply vec_ext <;> simp only [cMap, vr_add, vi_add, map_add]
  map_smul' a b := by
    change cMap p (a • b) = a • cMap p b
    apply vec_ext <;> simp only [cMap, vr_smul, vi_smul, map_smul]

private theorem mem_complex_kernel (p : E →ₗ[ℝ] D) (a : CVec E) :
    a ∈ (complexify p).ker ↔ p (vr a) = 0 ∧ p (vi a) = 0 := by
  change complexify p a = 0 ↔ _
  constructor
  · intro h
    exact ⟨congrArg (fun b : CVec D => vr b) h,
      congrArg (fun b : CVec D => vi b) h⟩
  · intro h
    exact vec_ext h.1 h.2

private theorem mem_anti_graph (p : E →ₗ[ℝ] D) (J : p.ker →ₗ[ℝ] p.ker)
    (sq : ∀ a, J (J a) = -a) (b : CVec E) :
    b ∈ antiVertical p J sq ↔ ∃ a : p.ker, b = vec a.val (J a).val := by
  rfl

end Complexification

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

abbrev differential (x : X) : RealT B V x →ₗ[ℝ] B :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x).toLinearMap

abbrev complexVertical (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  (complexify (differential P x)).ker

abbrev holomorphicVertical (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  eigen10 B V P.f P.J P.square x

abbrev antiholomorphicVertical (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  antiVertical (differential P x) (P.J x) (P.square x)

local notation "R" => verticalSpace B V P.f
local notation "T" => ComplexTangent B V
local notation "CV" => complexVertical P
local notation "K" => holomorphicVertical P
local notation "KB" => antiholomorphicVertical P

private theorem mem_holomorphic (x : X) (a : T x) :
    a ∈ K x ↔ ∃ k : R x, a = vec k.val (-(P.J x k).val) :=
  mem_anti_graph (differential P x) (-(P.J x)) (negativeSquare B V P.f P.J P.square x) a

private theorem mem_antiholomorphic (x : X) (a : T x) :
    a ∈ KB x ↔ ∃ k : R x, a = vec k.val (P.J x k).val :=
  mem_anti_graph (differential P x) (P.J x) (P.square x) a

private theorem conjugate_type (x : X) (a : T x) :
    a ∈ K x ↔ barV a ∈ KB x := by
  rw [mem_holomorphic P, mem_antiholomorphic P]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    apply vec_ext
    · rfl
    · change -(-(P.J x k).val) = (P.J x k).val
      exact neg_neg _
  · rintro ⟨k, h⟩
    have hr := congrArg (fun b : T x => vr b) h
    have hi := congrArg (fun b : T x => vi b) h
    change vr a = k.val at hr
    change -vi a = (P.J x k).val at hi
    refine ⟨k, ?_⟩
    apply vec_ext
    · simpa only [vr_vec] using hr
    · simpa only [vi_vec, neg_neg] using congrArg (fun b : RealT B V x => -b) hi

private theorem holomorphic_le (x : X) : K x ≤ CV x := by
  intro a ha
  obtain ⟨k, rfl⟩ := (mem_holomorphic P x a).mp ha
  have hj : differential P x (P.J x k).val = 0 := (P.J x k).property
  exact (mem_complex_kernel (differential P x) _).mpr
    ⟨k.property, by simp only [vi_vec, map_neg, hj, neg_zero]⟩

private theorem antiholomorphic_le (x : X) : KB x ≤ CV x := by
  intro a ha
  obtain ⟨k, rfl⟩ := (mem_antiholomorphic P x a).mp ha
  exact (mem_complex_kernel (differential P x) _).mpr ⟨k.property, (P.J x k).property⟩

private theorem types_intersect_zero (x : X) (a : T x)
    (ha : a ∈ K x) (hb : a ∈ KB x) : a = 0 := by
  obtain ⟨k, hk⟩ := (mem_holomorphic P x a).mp ha
  obtain ⟨l, hl⟩ := (mem_antiholomorphic P x a).mp hb
  have hkl : k = l := Subtype.ext (congrArg (fun b : T x => vr b) (hk.symm.trans hl))
  subst l
  have hj : -(P.J x k) = P.J x k :=
    Subtype.ext (congrArg (fun b : T x => vi b) (hk.symm.trans hl))
  have hsum : P.J x k + P.J x k = 0 := by
    calc
      P.J x k + P.J x k = -(P.J x k) + P.J x k := congrArg (fun b => b + P.J x k) hj.symm
      _ = 0 := neg_add_cancel _
  have hj0 : P.J x k = 0 := by
    calc
      P.J x k = (1 / 2 : ℝ) • (P.J x k + P.J x k) := by
        rw [smul_add, ← add_smul]
        norm_num
      _ = 0 := by rw [hsum, smul_zero]
  have hk0 : k = 0 := by
    have hn : -k = 0 := by rw [← P.square x k, hj0, map_zero]
    simpa using hn
  rw [hk, hk0, map_zero]
  apply vec_ext
  · rfl
  · change -(0 : RealT B V x) = 0
    simp

private def realCoordinate (x : X) (a : CV x) : R x :=
  ⟨vr a.val, ((mem_complex_kernel (differential P x) a.val).mp a.property).1⟩

private def imagCoordinate (x : X) (a : CV x) : R x :=
  ⟨vi a.val, ((mem_complex_kernel (differential P x) a.val).mp a.property).2⟩

private def positiveCoordinate (x : X) (a : CV x) : R x :=
  (1 / 2 : ℝ) • (realCoordinate P x a + P.J x (imagCoordinate P x a))

private def negativeCoordinate (x : X) (a : CV x) : R x :=
  realCoordinate P x a - positiveCoordinate P x a

private def positivePart (x : X) (a : CV x) : K x :=
  let k := positiveCoordinate P x a
  ⟨vec k.val (-(P.J x k).val), (mem_holomorphic P x _).mpr ⟨k, rfl⟩⟩

private def negativePart (x : X) (a : CV x) : KB x :=
  let k := negativeCoordinate P x a
  ⟨vec k.val (P.J x k).val, (mem_antiholomorphic P x _).mpr ⟨k, rfl⟩⟩

private theorem parts_add (x : X) (a : CV x) :
    (positivePart P x a).val + (negativePart P x a).val = a.val := by
  let r := realCoordinate P x a
  let t := imagCoordinate P x a
  let k := positiveCoordinate P x a
  have hj : P.J x k = (1 / 2 : ℝ) • (P.J x r - t) := by
    change P.J x ((1 / 2 : ℝ) • (r + P.J x t)) = _
    rw [map_smul, map_add, P.square x t, sub_eq_add_neg]
  have hj2 : P.J x k + P.J x k = P.J x r - t := by
    rw [hj, ← add_smul]
    norm_num
  have hr : k + (r - k) = r := by abel
  have hi : -(P.J x k) + P.J x (r - k) = t := by
    rw [map_sub]
    calc
      _ = P.J x r - (P.J x k + P.J x k) := by abel
      _ = t := by
        rw [hj2]
        abel
  apply vec_ext
  · simp only [vr_add, vr_vec, positivePart, negativePart]
    change k.val + (r - k).val = r.val
    have h := congrArg (fun b : R x => b.val) hr
    change k.val + (r - k).val = r.val at h
    exact h
  · simp only [vi_add, vi_vec, positivePart, negativePart]
    change -(P.J x k).val + (P.J x (r - k)).val = t.val
    have h := congrArg (fun b : R x => b.val) hi
    change -(P.J x k).val + (P.J x (r - k)).val = t.val at h
    exact h

private def addTypes (x : X) : K x × KB x →ₗ[ℂ] CV x where
  toFun b := ⟨b.1.val + b.2.val, (CV x).add_mem
    (holomorphic_le P x b.1.property) (antiholomorphic_le P x b.2.property)⟩
  map_add' a b := by
    apply Subtype.ext
    change (a.1.val + b.1.val) + (a.2.val + b.2.val) =
      (a.1.val + a.2.val) + (b.1.val + b.2.val)
    abel
  map_smul' c a := by
    apply Subtype.ext
    change c • a.1.val + c • a.2.val = c • (a.1.val + a.2.val)
    exact (smul_add c _ _).symm

private theorem addTypes_bijective (x : X) : Function.Bijective (addTypes P x) := by
  constructor
  · intro a b h
    have he : a.1.val + a.2.val = b.1.val + b.2.val :=
      congrArg (fun q : CV x => q.val) h
    have hd : a.1.val - b.1.val = b.2.val - a.2.val := by
      calc
        _ = (a.1.val + a.2.val) - (b.1.val + a.2.val) := by abel
        _ = _ := by
          rw [he]
          abel
    have hz := types_intersect_zero P x (a.1.val - b.1.val)
      ((K x).sub_mem a.1.property b.1.property)
      (hd.symm ▸ (KB x).sub_mem b.2.property a.2.property)
    have hfirst := sub_eq_zero.mp hz
    refine Prod.ext (Subtype.ext hfirst) (Subtype.ext ?_)
    exact add_left_cancel (show b.1.val + a.2.val = b.1.val + b.2.val by
      simpa only [hfirst] using he)
  · intro a
    exact ⟨(positivePart P x a, negativePart P x a), Subtype.ext (parts_add P x a)⟩

private def split (x : X) : CV x ≃ₗ[ℂ] (K x × KB x) :=
  (LinearEquiv.ofBijective (addTypes P x) (addTypes_bijective P x)).symm

private theorem split_parts (x : X) (a : CV x) :
    split P x a = (positivePart P x a, negativePart P x a) := by
  have h : (split P x).symm (positivePart P x a, negativePart P x a) = a :=
    Subtype.ext (parts_add P x a)
  rw [← (split P x).apply_symm_apply (positivePart P x a, negativePart P x a), h]

private theorem smooth_add_tangent {a b : (y : X) → RealT B V y} {x : X}
    (ha : SmoothTangentAt B V a x) (hb : SmoothTangentAt B V b x) :
    SmoothTangentAt B V (fun y => a y + b y) x := by
  unfold SmoothTangentAt at ha hb ⊢
  simp only [map_add]
  rw [contMDiffAt_iff] at ha hb ⊢
  refine ⟨ha.1.add hb.1, ?_⟩
  have h := ha.2.add hb.2
  first
  | exact h
  | simpa [Function.comp_def] using h
  | simpa [extChartAt_model_space_eq_id, Function.comp_def, Pi.add_apply] using h

private theorem smooth_smul_tangent (c : ℝ) {a : (y : X) → RealT B V y} {x : X}
    (ha : SmoothTangentAt B V a x) : SmoothTangentAt B V (fun y => c • a y) x := by
  have hconst : ContDiff ℝ ∞ (fun _ : B × V => c) := contDiff_const
  have hid : ContDiff ℝ ∞ (fun q : B × V => q) := contDiff_id
  have hc : ContDiff ℝ ∞ (fun q : B × V => c • q) := hconst.smul hid
  have h : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
      (fun y => c • chartD B V x y (a y)) x := hc.contMDiff.contMDiffAt.comp x ha
  simpa only [SmoothTangentAt, map_smul] using h

private theorem smooth_neg_tangent {a : (y : X) → RealT B V y} {x : X}
    (ha : SmoothTangentAt B V a x) : SmoothTangentAt B V (fun y => -a y) x := by
  simpa only [neg_one_smul] using smooth_smul_tangent (-1) ha

private theorem smooth_parts (a : (y : X) → CV y) (x : X)
    (ha : SmoothComplexAt B V (fun y => (a y).val) x) :
    SmoothComplexAt B V (fun y => (positivePart P y (a y)).val) x ∧
      SmoothComplexAt B V (fun y => (negativePart P y (a y)).val) x := by
  have hr : SmoothTangentAt B V (fun y => (realCoordinate P y (a y)).val) x := ha.1
  have ht : SmoothTangentAt B V (fun y => (imagCoordinate P y (a y)).val) x := ha.2
  have hJt := P.smooth_J (fun y => imagCoordinate P y (a y)) x ht
  have hk : SmoothTangentAt B V (fun y => (positiveCoordinate P y (a y)).val) x :=
    smooth_smul_tangent (1 / 2) (smooth_add_tangent hr hJt)
  have hl : SmoothTangentAt B V (fun y => (negativeCoordinate P y (a y)).val) x := by
    change SmoothTangentAt B V
      (fun y => (realCoordinate P y (a y)).val - (positiveCoordinate P y (a y)).val) x
    simpa only [sub_eq_add_neg] using smooth_add_tangent hr (smooth_neg_tangent hk)
  have hJk := P.smooth_J (fun y => positiveCoordinate P y (a y)) x hk
  have hJl := P.smooth_J (fun y => negativeCoordinate P y (a y)) x hl
  exact ⟨⟨hk, smooth_neg_tangent hJk⟩, ⟨hl, hJl⟩⟩

private theorem smooth_split (a : (y : X) → CV y) (x : X) :
    SmoothComplexAt B V (fun y => (a y).val) x ↔
      SmoothComplexAt B V (fun y => (split P y (a y)).1.val) x ∧
      SmoothComplexAt B V (fun y => (split P y (a y)).2.val) x := by
  constructor
  · intro ha
    simpa only [split_parts] using smooth_parts P a x ha
  · rintro ⟨hk, hl⟩
    have he : (fun y => (split P y (a y)).1.val + (split P y (a y)).2.val) =
        (fun y => (a y).val) := by
      funext y
      exact congrArg (fun q : CV y => q.val) ((split P y).symm_apply_apply (a y))
    rw [← he]
    exact ⟨by simpa only [vr_add] using smooth_add_tangent hk.1 hl.1,
      by simpa only [vi_add] using smooth_add_tangent hk.2 hl.2⟩

private def project (x : X) : CV x →ₗ[ℂ] K x :=
  (LinearMap.fst ℂ (K x) (KB x)).comp (split P x).toLinearMap

private theorem project_kernel (x : X) :
    (project P x).ker = (KB x).comap (CV x).subtype := by
  ext a
  change project P x a = 0 ↔ a.val ∈ KB x
  constructor
  · intro ha
    have hk : (split P x a).1 = 0 := ha
    have h := congrArg (fun q : CV x => q.val) ((split P x).symm_apply_apply a)
    change (split P x a).1.val + (split P x a).2.val = a.val at h
    rw [hk] at h
    change (0 : T x) + (split P x a).2.val = a.val at h
    rw [zero_add] at h
    rw [← h]
    exact (split P x a).2.property
  · intro ha
    let b : KB x := ⟨a.val, ha⟩
    have h : (split P x).symm (0, b) = a := by
      apply Subtype.ext
      change (0 : T x) + a.val = a.val
      exact zero_add _
    rw [← h]
    exact congrArg Prod.fst ((split P x).apply_symm_apply (0, b))

/-- The conjugate type bundles split the complexified differential kernel.
The smooth complex-linear projection onto the positive type has kernel
identified with the negative type by its inclusion in the ambient tangent. -/
theorem smoothVerticalTypeProjection :
    (∀ x, Disjoint (K x) (KB x) ∧ K x ⊔ KB x = CV x ∧
      ∀ a : T x, a ∈ K x ↔ barV a ∈ KB x) ∧
    ∃ e : (x : X) → CV x ≃ₗ[ℂ] (K x × KB x),
      (∀ (x : X) (k : K x) (b : KB x), ((e x).symm (k, b)).val = k.val + b.val) ∧
      (∀ (a : (y : X) → CV y) (x : X),
        SmoothComplexAt B V (fun y => (a y).val) x ↔
          SmoothComplexAt B V (fun y => (e y (a y)).1.val) x ∧
          SmoothComplexAt B V (fun y => (e y (a y)).2.val) x) ∧
      ∃ ρ : (x : X) → CV x →ₗ[ℂ] K x,
        (∀ (x : X) (k : K x) (b : KB x), ρ x ((e x).symm (k, b)) = k) ∧
        (∀ x, (ρ x).ker = (KB x).comap (CV x).subtype) ∧
        ∀ (a : (y : X) → CV y) (x : X),
          SmoothComplexAt B V (fun y => (a y).val) x →
            SmoothComplexAt B V (fun y => (ρ y (a y)).val) x := by
  refine ⟨?_, split P, ?_, smooth_split P, project P, ?_, project_kernel P, ?_⟩
  · intro x
    refine ⟨?_, ?_, conjugate_type P x⟩
    · intro A hK hB a ha
      change a = 0
      exact types_intersect_zero P x a (hK ha) (hB ha)
    · apply le_antisymm (sup_le (holomorphic_le P x) (antiholomorphic_le P x))
      intro a ha
      let b : CV x := ⟨a, ha⟩
      have h : (positivePart P x b).val + (negativePart P x b).val = a := parts_add P x b
      have hK : K x ≤ K x ⊔ KB x := le_sup_left
      have hB : KB x ≤ K x ⊔ KB x := le_sup_right
      rw [← h]
      exact (K x ⊔ KB x).add_mem (hK (positivePart P x b).property)
        (hB (negativePart P x b).property)
  · intros
    rfl
  · intro x k b
    exact congrArg Prod.fst ((split P x).apply_symm_apply (k, b))
  · intro a x ha
    exact ((smooth_split P a x).mp ha).1

end NzLean.Foundations.VerticalTypeProjection

end
