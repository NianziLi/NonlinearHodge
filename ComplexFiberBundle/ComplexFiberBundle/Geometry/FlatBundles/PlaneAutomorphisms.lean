import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The three automorphisms in the noncompact-fiber example. -/
noncomputable section
namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

abbrev Plane := ℂ × ℂ

def biholomorphic : Subgroup (Equiv.Perm Plane) where
  carrier := {f | Differentiable ℂ (fun z => f z) ∧
    Differentiable ℂ (fun z => f.symm z)}
  one_mem' := ⟨differentiable_id, differentiable_id⟩
  mul_mem' := by
    rintro f g ⟨hf, hfi⟩ ⟨hg, hgi⟩
    exact ⟨hf.comp hg, hgi.comp hfi⟩
  inv_mem' := by
    rintro f ⟨hf, hfi⟩
    exact ⟨hfi, hf⟩

abbrev PlaneAut := ↥biholomorphic

def M : PlaneAut := by
  let e : Equiv.Perm Plane := {
    toFun := fun p => (p.1, Complex.exp p.1 * p.2)
    invFun := fun p => (p.1, Complex.exp (-p.1) * p.2)
    left_inv := fun p => by simp [← mul_assoc, ← Complex.exp_add]
    right_inv := fun p => by simp [← mul_assoc, ← Complex.exp_add] }
  exact ⟨e, ⟨show Differentiable ℂ (fun p : Plane => (p.1, Complex.exp p.1 * p.2)) by fun_prop,
    show Differentiable ℂ (fun p : Plane => (p.1, Complex.exp (-p.1) * p.2)) by fun_prop⟩⟩

def T (t : ℂ) : PlaneAut := by
  let e : Equiv.Perm Plane := {
    toFun := fun p => (p.1, p.2 + t)
    invFun := fun p => (p.1, p.2 - t)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  exact ⟨e, ⟨show Differentiable ℂ (fun p : Plane => (p.1, p.2 + t)) by fun_prop,
    show Differentiable ℂ (fun p : Plane => (p.1, p.2 - t)) by fun_prop⟩⟩

theorem M_apply (z w : ℂ) : M.val (z,w) = (z, Complex.exp z * w) := rfl
theorem T_apply (t z w : ℂ) : (T t).val (z,w) = (z,w+t) := rfl

def generatorImages (i : Fin 3) : PlaneAut := ![M, T 1, T (Real.sqrt 2 : ℂ)] i

theorem T_add (s t : ℂ) : T (s+t) = T s * T t := by
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨z,w⟩
  change (z,w + (s+t)) = (z,w + t + s)
  simp [add_assoc, add_comm s t]

theorem T_zpow (t : ℂ) (m : ℤ) : (T t) ^ m = T (m * t) := by
  let h : Multiplicative ℂ →* PlaneAut :=
    { toFun := fun x => T x.toAdd
      map_one' := by
        apply Subtype.ext
        apply Equiv.ext
        rintro ⟨z,w⟩
        exact Prod.ext rfl (add_zero w)
      map_mul' := fun x y => T_add _ _ }
  simpa [h, toAdd_zpow, zsmul_eq_mul] using (h.map_zpow (Multiplicative.ofAdd t) m).symm

theorem M_deriv (z w : ℂ) (v : Plane) :
    fderiv ℂ (fun x => M.val x) (z,w) v =
      (v.1, Complex.exp z * (w * v.1 + v.2)) := by
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := (z,w))).prodMk
    (hasFDerivAt_fst.cexp.mul hasFDerivAt_snd)
  exact (congrArg (fun d : Plane →L[ℂ] Plane => d v) h.fderiv).trans
    (Prod.ext rfl (show Complex.exp z * v.2 + w * (Complex.exp z * v.1) =
      Complex.exp z * (w * v.1 + v.2) by ring))

theorem T_deriv (t z w : ℂ) (v : Plane) :
    fderiv ℂ (fun x => (T t).val x) (z,w) v = v := by
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := (z,w))).prodMk
    (hasFDerivAt_snd.add_const t)
  exact congrArg (fun d : Plane →L[ℂ] Plane => d v) h.fderiv

/-- The derivative relations forced on every invariant space of fields
when the action contains the three chosen automorphisms. -/
theorem generator_pushforwards {G : Type*} [Group G] (φ : G →* Equiv.Perm Plane)
    (h : ∀ i, (generatorImages i).val ∈ Set.range φ)
    (V : Submodule ℂ (Plane → Plane))
    (inv : ∀ g : G, ∀ v ∈ V, ∃ u ∈ V, ∀ p,
      u (φ g p) = fderiv ℂ (fun q => φ g q) p (v p)) :
    (∀ v ∈ V, ∃ u ∈ V, ∀ z w : ℂ, u (z, Complex.exp z * w) =
      ((v (z,w)).1, Complex.exp z * (w * (v (z,w)).1 + (v (z,w)).2))) ∧
    (∀ m n : ℤ, ∀ v ∈ V, ∃ u ∈ V, ∀ z w : ℂ,
      u (z, w + ((m : ℂ) + (n : ℂ) * (Real.sqrt 2 : ℂ))) = v (z,w)) := by
  obtain ⟨g, hg⟩ := h 0
  obtain ⟨a, ha⟩ := h 1
  obtain ⟨b, hb⟩ := h 2
  change φ g = M.val at hg
  change φ a = (T 1).val at ha
  change φ b = (T (Real.sqrt 2 : ℂ)).val at hb
  constructor
  · intro v hv
    obtain ⟨u,hu,eq⟩ := inv g v hv
    rw [hg] at eq
    exact ⟨u,hu,fun z w => (eq (z,w)).trans (M_deriv z w _)⟩
  · intro m n v hv
    have e : φ (a ^ m * b ^ n) = (T ((m : ℂ) + n * (Real.sqrt 2 : ℂ))).val := by
      rw [map_mul, map_zpow, map_zpow, ha, hb, T_add]
      change ((T 1) ^ m * (T (Real.sqrt 2 : ℂ)) ^ n).val = _
      rw [T_zpow, T_zpow, mul_one]
    obtain ⟨u,hu,eq⟩ := inv (a ^ m * b ^ n) v hv
    rw [e] at eq
    exact ⟨u,hu,fun z w => (eq (z,w)).trans (T_deriv _ z w _)⟩

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy
