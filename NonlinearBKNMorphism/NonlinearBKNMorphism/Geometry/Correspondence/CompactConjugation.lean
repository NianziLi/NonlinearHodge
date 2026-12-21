import NonlinearBKNMorphism.Geometry.Correspondence.ComplexInfinitesimal

/-!
# Conjugation in a compact real form

The decomposition 𝔤 = 𝔨 + i𝔨, together with total reality, defines
the conjugation. Closure of the real form under the bracket suffices
to prove the antilinear Lie algebra identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open NonlinearHodge.PaperGeometry

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

structure CompactConjugation (T : Submodule ℝ D) : Prop where
  split : ∀ x : D, ∃ a b : D, a ∈ T ∧ b ∈ T ∧ x = a + Complex.I • b
  real : ∀ x ∈ T, Complex.I • x ∈ T → x = 0

namespace CompactConjugation

variable {T : Submodule ℝ D} (h : CompactConjugation T)

include h in
private theorem unique {x y u v : D} (hx : x ∈ T) (hy : y ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (he : x + Complex.I • y = u + Complex.I • v) :
    x - Complex.I • y = u - Complex.I • v := by
  have he' : Complex.I • (y - v) = u - x := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)
  have hh := h.real _ (T.sub_mem hy hv) (he'.symm ▸ T.sub_mem hu hx)
  rw [sub_eq_zero.mp hh] at he ⊢
  rw [add_right_cancel he]

private def project (x : D) : D :=
  let e := h.split x
  e.choose - Complex.I • e.choose_spec.choose

private theorem project_apply {a b : D} (ha : a ∈ T) (hb : b ∈ T) :
    h.project (a + Complex.I • b) = a - Complex.I • b :=
  let e := (h.split (a + Complex.I • b)).choose_spec.choose_spec
  h.unique e.1 e.2.1 ha hb e.2.2.symm

def realLinear : D →ₗ[ℝ] D where
  toFun := h.project
  map_add' x y := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
    obtain ⟨u,v,hu,hv,rfl⟩ := h.split y
    have he : a + Complex.I • b + (u + Complex.I • v) = a + u + Complex.I • (b+v) := by
      rw [smul_add]
      abel
    rw [he,h.project_apply (T.add_mem ha hu) (T.add_mem hb hv),
      h.project_apply ha hb,h.project_apply hu hv,smul_add]
    abel
  map_smul' c x := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
    rw [smul_add,smul_comm c Complex.I,h.project_apply (T.smul_mem c ha) (T.smul_mem c hb),
      h.project_apply ha hb,smul_sub,RingHom.id_apply,smul_comm c Complex.I]

theorem apply_I (x : D) : h.realLinear (Complex.I • x) = -(Complex.I • h.realLinear x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
  have he : Complex.I • (a + Complex.I • b) = -b + Complex.I • a := by
    rw [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm]
  rw [he]
  change h.project _ = -(Complex.I • h.project _)
  rw [h.project_apply (T.neg_mem hb) ha,h.project_apply ha hb,smul_sub,smul_smul,
    Complex.I_mul_I,neg_one_smul]
  abel

def conjugation : D →ₗ⋆[ℂ] D where
  toFun := h.realLinear
  map_add' := map_add _
  map_smul' c x := by
    rw [complex_smul_split c x,map_add,map_smul,map_smul,h.apply_I,
      complex_smul_split (starRingEnd ℂ c),Complex.conj_re,Complex.conj_im,neg_smul,smul_neg]

theorem fixed {x : D} (hx : x ∈ T) : h.conjugation x = x := by
  change h.project _ = _
  simpa using h.project_apply hx T.zero_mem

theorem involutive : Function.Involutive h.conjugation := by
  intro x
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
  simp only [map_add,map_smulₛₗ,h.fixed ha,h.fixed hb,Complex.conj_I,map_neg,neg_neg]

theorem bracket {C : D → D → D} (hc : IsBilinearMap ℂ C)
    (ht : ∀ a ∈ T, ∀ b ∈ T, C a b ∈ T) (x y : D) :
    h.conjugation (C x y) = C (h.conjugation x) (h.conjugation y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
  obtain ⟨u,v,hu,hv,rfl⟩ := h.split y
  simp only [hc.add_left,hc.add_right,hc.smul_left,hc.smul_right,map_add,map_smulₛₗ,
    h.fixed ha,h.fixed hb,h.fixed hu,h.fixed hv,h.fixed (ht _ ha _ hu),h.fixed (ht _ hb _ hu),
    h.fixed (ht _ ha _ hv),h.fixed (ht _ hb _ hv)]

end CompactConjugation

namespace CompactConjugation

variable {T : Submodule ℝ D} (h : CompactConjugation T)

include h in
theorem transport (f : D →ₗ[ℂ] D) (hf : Function.Bijective f) :
    CompactConjugation (T.map (f.restrictScalars ℝ)) where
  split x := by
    obtain ⟨u,rfl⟩ := hf.surjective x
    obtain ⟨a,b,ha,hb,rfl⟩ := h.split u
    exact ⟨f a,f b,⟨_,ha,rfl⟩,⟨_,hb,rfl⟩,by rw [map_add,map_smul]⟩
  real := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    have e : b = Complex.I • a := hf.injective ((show f b = Complex.I • f a from he).trans
      (map_smul f Complex.I a).symm)
    rw [h.real a ha (e ▸ hb),map_zero]

/-- Ambient real-form condition pulled back by the tangent map of a
faithful matrix representation. -/
theorem of_coordinates {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (d : D →ₗ[ℂ] M) (hd : Function.Injective d) (p : M → Prop)
    (hp : ∀ u, p u ↔ ∃ v ∈ T, d v = u)
    (hs : ∀ u, ∃ x y, p x ∧ p y ∧ d u = x + Complex.I • y)
    (ht : ∀ x, p x → p (Complex.I • x) → x = 0) : CompactConjugation T where
  split u := by
    obtain ⟨_,_,hx,hy,he⟩ := hs u
    obtain ⟨a,ha,rfl⟩ := (hp _).mp hx
    obtain ⟨b,hb,rfl⟩ := (hp _).mp hy
    exact ⟨a,b,ha,hb,hd (by rw [he,map_add,map_smul])⟩
  real x hx hi := by
    apply hd
    rw [map_zero]
    exact ht _ ((hp _).mpr ⟨_,hx,rfl⟩) ((hp _).mpr ⟨_,hi,map_smul _ _ _⟩)

end CompactConjugation

end NonlinearBKNMorphism.Graphs.Hamiltonian
