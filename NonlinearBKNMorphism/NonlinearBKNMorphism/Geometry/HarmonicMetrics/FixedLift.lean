import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Order.Minimal

noncomputable section
open Module Filter
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (T : G →* Module.End ℂ V)

/-- Average over the finite image, without assuming the source group finite. -/
theorem fixed_lift_of_finite (v : V) (N : Submodule ℂ V)
    (fixed : ∀ g, T g v - v ∈ N) (h : (Set.range T).Finite) :
    ∃ w, w - v ∈ N ∧ ∀ g, T g w = w := by
  classical
  let J := Set.range T
  let : Fintype J := h.fintype
  have : Nonempty J := ⟨⟨T 1,1,rfl⟩⟩
  let m : ℂ := Fintype.card J
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let s := ∑ j : J, j.val v
  refine ⟨m⁻¹ • s,?_,?_⟩
  · have hn : ∑ j : J, (j.val v - v) ∈ N := by
      apply N.sum_mem
      rintro ⟨_,g,rfl⟩ _
      exact fixed g
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      at hn
    have he : m⁻¹ • (s - m • v) ∈ N := N.smul_mem _ hn
    rwa [smul_sub, inv_smul_smul₀ hm] at he
  · intro g
    let L (a : G) (j : J) : J := ⟨T a * j.val, by
      obtain ⟨b,hb⟩ := j.property
      exact ⟨a*b,by rw [map_mul,hb]⟩⟩
    let e : J ≃ J := {
      toFun := L g
      invFun := L g⁻¹
      left_inv := fun j => Subtype.ext (by
        change T g⁻¹ * (T g * j.val) = j.val
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])
      right_inv := fun j => Subtype.ext (by
        change T g * (T g⁻¹ * j.val) = j.val
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]) }
    rw [map_smul]
    congr 1
    unfold s
    rw [map_sum]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [FiniteDimensional ℂ V]

/-- The kernel of a sufficiently high power of a commuting endomorphism
with nonzero trace is proper and still surjects onto the quotient. -/
theorem trace_descent (v : V) (N : Submodule ℂ V) (C : Module.End ℂ V)
    (hC : LinearMap.trace ℂ V C ≠ 0) (he : ∀ g, T g * C = C * T g)
    (hN : ∀ u, C u ∈ N) :
    ∃ K : Submodule ℂ V, K ≠ ⊤ ∧ (∀ g, ∀ u ∈ K, T g u ∈ K) ∧
      ∃ u ∈ K, u - v ∈ N := by
  obtain ⟨n,hn,hpos⟩ := ((LinearMap.eventually_codisjoint_ker_pow_range_pow C).and
    (eventually_gt_atTop (0 : ℕ))).exists
  refine ⟨LinearMap.ker (C ^ n),?_,?_,?_⟩
  · intro h
    have hz : C ^ n = 0 := LinearMap.ker_eq_top.mp h
    exact hC (isNilpotent_iff_eq_zero.mp
      (LinearMap.isNilpotent_trace_of_isNilpotent (show IsNilpotent C from ⟨n,hz⟩)))
  · intro g u hu
    have hcomm := (show Commute (T g) C from he g).pow_right n
    rw [LinearMap.mem_ker] at hu ⊢
    change (C ^ n * T g) u = 0
    rw [← hcomm.eq, mul_apply_eq_comp, hu, map_zero]
  · have hv : v ∈ LinearMap.ker (C ^ n) ⊔ LinearMap.range (C ^ n) := by
      rw [hn.eq_top]
      exact Submodule.mem_top
    obtain ⟨u,hu,w,⟨z,rfl⟩,hw⟩ := Submodule.mem_sup.mp hv
    refine ⟨u,hu,?_⟩
    rw [← hw, sub_add_cancel_left]
    apply N.neg_mem
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [pow_succ', mul_apply_eq_comp]
    exact hN _

/-- Lift a fixed coset by descending through stable subspaces. -/
theorem fixed_lift (v : V) (N : Submodule ℂ V)
    (stable : ∀ g, ∀ w ∈ N, T g w ∈ N)
    (fixed : ∀ g, T g v - v ∈ N)
    (h : ∀ (U : Submodule ℂ V) (S : G →* Module.End ℂ U),
      (∀ g u, (S g u : V) = T g u) → ∀ M : Submodule ℂ U, (∀ g u, S g u - u ∈ M) →
      (Set.range S).Finite ∨ ∃ C : Module.End ℂ U, LinearMap.trace ℂ U C ≠ 0 ∧
        (∀ g, S g * C = C * S g) ∧ (∀ u, C u ∈ M)) :
    ∃ w, w - v ∈ N ∧ ∀ g, T g w = w := by
  let P := fun U : Submodule ℂ V =>
    (∀ g, ∀ u ∈ U, T g u ∈ U) ∧ (∀ g, ∀ u ∈ U, T g u - u ∈ N) ∧ ∃ u ∈ U, u - v ∈ N
  let W : Submodule ℂ V := {
    carrier := {u | ∀ g, T g u - u ∈ N}
    zero_mem' := fun _ => by simp
    add_mem' := by
      intro u w hu hw g
      rw [map_add, add_sub_add_comm]
      exact N.add_mem (hu g) (hw g)
    smul_mem' := by
      intro c u hu g
      rw [map_smul, ← smul_sub]
      exact N.smul_mem c (hu g) }
  have hw : P W := by
    refine ⟨?_,fun g _ hu => hu g,v,fixed,by simp⟩
    intro g u hu k
    have en := stable g _ (hu (g⁻¹ * k * g))
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
      map_mul, mul_apply_eq_comp] at en
    exact en
  obtain ⟨U,⟨hU,hN,u,hu,hv⟩,hmin⟩ := exists_minimal_of_wellFoundedLT P ⟨W,hw⟩
  let S : G →* Module.End ℂ U := {
    toFun := fun g => (T g).restrict (hU g)
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change T 1 x = x.val
      rw [map_one]
      rfl
    map_mul' := by
      intro g k
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change T (g*k) x = T g (T k x)
      rw [map_mul, mul_apply_eq_comp] }
  let M := N.comap U.subtype
  have hm (g : G) (x : U) : S g x - x ∈ M := hN g _ x.property
  let y : U := ⟨u,hu⟩
  rcases h U S (fun _ _ => rfl) M hm with hs | ⟨C,hC,he,hcm⟩
  · obtain ⟨w,hw,hf⟩ := fixed_lift_of_finite S y M (fun g => hm g y) hs
    refine ⟨w.val,?_,fun g => congrArg Subtype.val (hf g)⟩
    have ha : w.val - u ∈ N := hw
    simpa only [sub_add_sub_cancel] using N.add_mem ha hv
  · obtain ⟨K,hK,hKs,w,hw,hwm⟩ := trace_descent S y M C hC he hcm
    let D := K.map U.subtype
    have hd : D ≤ U := by
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    have hp : P D := by
      refine ⟨?_,fun g z hz => hN g z (hd hz),w.val,⟨w,hw,rfl⟩,?_⟩
      · rintro g _ ⟨z,hz,rfl⟩
        exact ⟨S g z,hKs g z hz,rfl⟩
      · have ha : w.val - u ∈ N := hwm
        simpa only [sub_add_sub_cancel] using N.add_mem ha hv
    have hle : U ≤ D := hmin hp hd
    exfalso
    apply hK
    apply top_unique
    intro z _
    obtain ⟨a,ha,ea⟩ := hle z.property
    exact (show a = z from Subtype.ext ea) ▸ ha

end ComplexFiberBundle.Geometry.HarmonicMetrics
