import ComplexFiberBundle.Geometry.HodgeVariation.NoReflectionPlane

noncomputable section

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {A : E →L[ℂ] E} {B : K →L[ℂ] K} {P : E →L[ℂ] F} {T : K →L[ℂ] E}

/-- The average of the finite orbit is fixed and lies over the same base vector. -/
theorem fixed_over_vector (ha : ∀ z, P (A z) = P z)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, A^[n] x = x) (x : E) :
    ∃ u : E, A u = u ∧ P u = P x := by
  obtain ⟨n,hn,h⟩ := hf
  let s (k : ℕ) := ∑ i ∈ Finset.range k, A^[i] x
  have hs (k : ℕ) : A (s k) + x = s k + A^[k] x := by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have he : s (k+1) = s k + A^[k] x := Finset.sum_range_succ _ _
      rw [he,map_add,add_right_comm,ih,Function.iterate_succ_apply']
  have hp (k : ℕ) : P (A^[k] x) = P x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ha,ih]
  have hs' : A (s n) = s n := by
    have he := hs n
    rw [h] at he
    exact add_right_cancel he
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(n:ℂ)⁻¹ • s n,by rw [map_smul,hs'],?_⟩
  simp only [s,map_smul,map_sum,hp,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn']

/-- Every displacement is the image of a displacement on the kernel. -/
theorem displacement_from_kernel (ht : ∀ x, P x = 0 ↔ ∃ y, T y = x)
    (ha : ∀ z, P (A z) = P z) (hh : ∀ y, T (B y) = A (T y))
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, A^[n] x = x) (x : E) :
    ∃ y, T (B y - y) = A x - x := by
  obtain ⟨u,hu,hp⟩ := fixed_over_vector ha hf x
  obtain ⟨y,hy⟩ := (ht (x-u)).mp (by rw [map_sub,hp,sub_self])
  exact ⟨y,by rw [map_sub,hh,hy,map_sub,hu,sub_sub_sub_cancel_right]⟩

/-- A finite-order symmetry acting trivially on the quotient is determined,
at the identity, by its action on the kernel. -/
theorem id_of_kernel_id (ht : ∀ x, P x = 0 ↔ ∃ y, T y = x)
    (ha : ∀ z, P (A z) = P z) (hh : ∀ y, T (B y) = A (T y))
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, A^[n] x = x) (hB : B = ContinuousLinearMap.id ℂ K) :
    A = ContinuousLinearMap.id ℂ E := by
  ext x
  obtain ⟨y,hy⟩ := displacement_from_kernel ht ha hh hf x
  rw [hB,ContinuousLinearMap.id_apply,sub_self,map_zero] at hy
  exact sub_eq_zero.mp hy.symm

/-- Restriction to the kernel of an invariant projection cannot create
a rank-one displacement for a finite-order symmetry. -/
theorem NoReflection.restrict_kernel (hA : NoReflection A) (hT : Function.Injective T)
    (ht : ∀ x, P x = 0 ↔ ∃ y, T y = x)
    (ha : ∀ z, P (A z) = P z) (hh : ∀ y, T (B y) = A (T y))
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, A^[n] x = x) : NoReflection B := by
  intro x hx
  have hne : A (T x) - T x ≠ 0 := by
    rw [← hh,← map_sub]
    exact (map_ne_zero_iff T hT).mpr hx
  obtain ⟨z,hz⟩ := hA _ hne
  obtain ⟨y,hy⟩ := displacement_from_kernel ht ha hh hf z
  refine ⟨y,?_⟩
  intro h
  obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp h
  apply hz
  refine Submodule.mem_span_singleton.mpr ⟨a,?_⟩
  rw [← hh,← map_sub,← map_smul,he,hy]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
