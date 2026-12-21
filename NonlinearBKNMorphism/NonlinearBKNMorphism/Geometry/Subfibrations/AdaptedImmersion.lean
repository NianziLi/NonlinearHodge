import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedTransition

/-! Pointwise criteria for gluing the tangent image of a transverse immersion. -/

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations.Adapted

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {D B A G T : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
  [TopologicalSpace T] [ChartedSpace D T]

/-- Coordinate equalities obtained by applying the chain rule in the
source, ambient and base charts. The base and source derivatives need
only be bijective at this stage. -/
structure Diagram (du : D → A) (df : A → B) (e : A →ₗ[ℝ] G)
    (d : D →L[𝕜] G) (p : G →L[𝕜] B) : Prop where
  along : ∃ a : D → D, Function.Bijective a ∧ ∀ v, d v = e (du (a v))
  proj : ∃ b : B → B, Function.Bijective b ∧ b 0 = 0 ∧ ∀ v, p (e v) = b (df v)

variable {du : D → A} {df : A → B} {e : A →ₗ[ℝ] G} {d : D →L[𝕜] G} {p : G →L[𝕜] B}

theorem Diagram.injective (h : Diagram du df e d p)
    (hi : Function.Injective du) (he : Function.Injective e) : Function.Injective d := by
  obtain ⟨a,ha,h₁⟩ := h.along
  exact fun u v hu => ha.1 (hi (he (by rwa [← h₁,← h₁])))

theorem Diagram.onto (h : Diagram du df e d p)
    (hs : Function.Surjective (df ∘ du)) : Function.Surjective (p.comp d) := by
  obtain ⟨a,ha,h₁⟩ := h.along
  obtain ⟨b,hb,_,h₂⟩ := h.proj
  intro w
  obtain ⟨v,rfl⟩ := hb.2 w
  obtain ⟨u,rfl⟩ := hs v
  obtain ⟨z,rfl⟩ := ha.2 u
  exact ⟨z,by rw [ContinuousLinearMap.comp_apply,h₁,h₂]; rfl⟩

theorem Diagram.vertical (h : Diagram du df e d p) (v : A) :
    df v = 0 ↔ p (e v) = 0 := by
  obtain ⟨b,hb,h₀,h₂⟩ := h.proj
  rw [h₂,← hb.1.eq_iff (a := df v) (b := 0),h₀]

theorem Diagram.tangent (h : Diagram du df e d p) (he : Function.Injective e) (v : A) :
    (∃ w, df (du w) = 0 ∧ du w = v) ↔ df v = 0 ∧ e v ∈ d.range := by
  obtain ⟨a,ha,h₁⟩ := h.along
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,rfl⟩ := ha.2 w
    exact ⟨hw,z,h₁ z⟩
  · rintro ⟨hz,w,hw⟩
    have hu : du (a w) = v := he ((h₁ w).symm.trans hw)
    exact ⟨a w,by rwa [hu],hu⟩

/-- A local diagram of the actual tangent maps at every point suffices
to obtain the smooth differential data on the given base manifold. -/
def assemble (du : T → D → A) (df : T → A → B) (vertical tangent : T → A → Prop)
    (hv : ∀ x v, vertical x v ↔ df x v = 0)
    (ht : ∀ x v, tangent x v ↔ ∃ w, df x (du x w) = 0 ∧ du x w = v)
    (hi : ∀ x, Function.Injective (du x)) (hs : ∀ x, Function.Surjective (df x ∘ du x))
    (U : T → Set T) (hU : ∀ i, U i ∈ 𝓝 i)
    (f : T → T → A →ₗ[ℝ] G)
    (r : T → T → G →ₗ[ℝ] A)
    (hf : ∀ i x, x ∈ U i → Function.LeftInverse (r i x) (f i x))
    (hr : ∀ i x, x ∈ U i → Function.LeftInverse (f i x) (r i x))
    (d : T → T → D →L[𝕜] G) (p : T → T → G →L[𝕜] B)
    (hd : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,D →L[𝕜] G) ∞ (d i) x)
    (hp : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,G →L[𝕜] B) ∞ (p i) x)
    (h : ∀ i x, x ∈ U i → Diagram (du x) (df x) (f i x) (d i x) (p i x))
    (L : T → T → T → G →L[𝕜] G)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → ∀ v, L i j x v = f j x (r i x v))
    (hl : ∀ i j x, x ∈ U i → x ∈ U j →
      ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,G →L[𝕜] G) ∞ (L i j) x) :
    Data 𝕜 D B D G vertical tangent where
  source := U
  near := hU
  forward := f
  inverse := r
  left := hf
  right := hr
  d := d
  p := p
  injective i := (h i i (mem_of_mem_nhds (hU i))).injective (hi i)
    (hf i i (mem_of_mem_nhds (hU i))).injective
  onto i := (h i i (mem_of_mem_nhds (hU i))).onto (hs i)
  smooth_d := hd
  smooth_p := hp
  base i x hx v := (hv x v).trans ((h i x hx).vertical v)
  fiber i x hx v := (ht x v).trans (((h i x hx).tangent (hf i x hx).injective v).trans
    (and_congr_left' (hv x v).symm))
  change := L
  reads := he
  regular := hl

end NonlinearBKNMorphism.Subfibrations.Adapted
