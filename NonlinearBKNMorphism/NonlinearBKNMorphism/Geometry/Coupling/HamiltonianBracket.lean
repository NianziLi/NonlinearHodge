import NonlinearBKNMorphism.Geometry.Coupling.ClosedCartan

/-!
# The Hamiltonian of a bracket along the fibers

In a base chart, constant projected components force the commutator
to be vertical. Cartan's identity then computes its Hamiltonian by
differentiating the second Hamiltonian along the first vector field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter VectorField
open scoped Manifold Topology ContDiff

variable {E B X S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace E X] {x : X}

private theorem scalar_component {q : X → B} (ℓ : B →L[ℝ] ℝ)
    (hq : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ q x) (u : E) :
    D E ℝ (ℓ ∘ q) x u = ℓ (D E B q x u) := by
  have hl : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ ℓ (q x) :=
    contMDiffAt_iff_contDiffAt.mpr ℓ.contDiff.contDiffAt
  have h := mfderiv_comp x (hl.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, ℓ.hasFDerivAt.fderiv] at h
  exact DFunLike.congr_fun h u

private theorem constant_component {q : X → B} (ℓ : B →L[ℝ] ℝ)
    (hq : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ q y)
    (T : (y : X) → TangentSpace 𝓘(ℝ,E) y) {a : B}
    (hp : ∀ᶠ y in 𝓝 x, D E B q y (T y) = a) (v : E) :
    D E ℝ (fun y => D E ℝ (ℓ ∘ q) y (T y)) x v = 0 := by
  have he : (fun y => D E ℝ (ℓ ∘ q) y (T y)) =ᶠ[𝓝 x] fun _ => ℓ a := by
    filter_upwards [hq,hp] with y hy ha
    exact (scalar_component ℓ hy _).trans (congrArg ℓ ha)
  have hh := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_const] at hh
  exact DFunLike.congr_fun hh v

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    {H Y : (y : X) → TangentSpace 𝓘(ℝ,E) y} {a b : B}

private theorem bracket_constant_components {q : X → B}
    (hq : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ q y)
    (hH : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,H y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hY : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hp : ∀ᶠ y in 𝓝 x, D E B q y (H y) = a)
    (hv : ∀ᶠ y in 𝓝 x, D E B q y (Y y) = b) :
    D E B q x (mlieBracket 𝓘(ℝ,E) H Y x) = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro ℓ
  have hl : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ ℓ (q x) :=
    contMDiffAt_iff_contDiffAt.mpr ℓ.contDiff.contDiffAt
  have hh := derivative_commutator (hl.comp x hq.self_of_nhds) hH hY
  rw [constant_component ℓ hq Y hv (H x), constant_component ℓ hq H hp (Y x), sub_self,
      scalar_component ℓ hq.self_of_nhds (mlieBracket 𝓘(ℝ,E) H Y x)] at hh
  exact hh.symm

variable [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {f : X → S} {r : S}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
private theorem vertical_in_chart (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (hx : f x ∈ (chartAt B r).source) (v : E) :
    D E B (chartAt B r ∘ f) x v = 0 ↔ D E B f x v = 0 := by
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B r) (f x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt B r).open_source.mem_nhds hx)
  have d : D E B (chartAt B r ∘ f) x v = D B B (chartAt B r) (f x) (D E B f x v) :=
    DFunLike.congr_fun (mfderiv_comp x (hc.mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp))) v
  have hi : (D B B (chartAt B r) (f x)).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ,B)) (x := r) (y := f x)
      (by rwa [extChartAt_source])
  rw [d]
  constructor
  · intro h
    exact ((hi.inverse_apply_eq.mpr h.symm).symm.trans (map_zero _))
  · intro h
    rw [h,map_zero]

/-- Fields with constant components in one base chart have vertical bracket. -/
theorem bracket_vertical_of_constant (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (hx : f x ∈ (chartAt B r).source)
    (hH : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,H y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hY : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hp : ∀ᶠ y in 𝓝 x, D E B (chartAt B r ∘ f) y (H y) = a)
    (hv : ∀ᶠ y in 𝓝 x, D E B (chartAt B r ∘ f) y (Y y) = b) :
    D E B f x (mlieBracket 𝓘(ℝ,E) H Y x) = 0 := by
  apply (vertical_in_chart hf hx _).mp
  refine bracket_constant_components ?_ hH hY hp hv
  filter_upwards [hf.continuous.continuousAt.eventually
    ((chartAt B r).open_source.eventually_mem hx)] with y hy
  exact (contMDiffOn_chart.contMDiffAt
    ((chartAt B r).open_source.mem_nhds hy)).comp y (hf y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
private theorem neg_action {u v : X → ℝ} (he : u =ᶠ[𝓝 x] -v) (w : E) :
    D E ℝ u x w = -D E ℝ v x w := by
  have h := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_neg] at h
  exact DFunLike.congr_fun h w

/-- If the first field projects to a constant in a base chart and the second
is vertical, their bracket is vertical. Under mixed closedness, its fiberwise
Hamiltonian is the derivative of the second Hamiltonian along the first field. -/
theorem hamiltonian_bracket {W : Subfibrations.TwoForm E X} {h g : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed E B f W)
    (hx : f x ∈ (chartAt B r).source)
    (hH : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,H y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hY : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hp : ∀ᶠ y in 𝓝 x, D E B (chartAt B r ∘ f) y (H y) = a)
    (hv : ∀ᶠ y in 𝓝 x, D E B f y (Y y) = 0)
    (hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h x)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g x)
    (h₁ : ∀ᶠ y in 𝓝 x, ∀ v : E, D E B f y v = 0 → D E ℝ h y v = -val W y ![H y,v])
    (h₂ : ∀ᶠ y in 𝓝 x, ∀ v : E, D E B f y v = 0 → D E ℝ g y v = -val W y ![Y y,v])
    (he : ∀ v : E, D E B f x v = 0 → ∃ T : (y : X) → TangentSpace 𝓘(ℝ,E) y,
      T x = v ∧ ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun y => (⟨y,T y⟩ : TangentBundle 𝓘(ℝ,E) X)) x ∧
        ∀ᶠ y in 𝓝 x, D E B f y (T y) = 0) :
    D E B f x (mlieBracket 𝓘(ℝ,E) H Y x) = 0 ∧
    ∀ v : E, D E B f x v = 0 → D E ℝ (fun y => D E ℝ g y (H y)) x v =
      -val W x ![mlieBracket 𝓘(ℝ,E) H Y x,v] := by
  have proj (T : (y : X) → TangentSpace 𝓘(ℝ,E) y)
      (ht : ∀ᶠ y in 𝓝 x, D E B f y (T y) = 0) :
      ∀ᶠ y in 𝓝 x, D E B (chartAt B r ∘ f) y (T y) = 0 := by
    filter_upwards [ht,hf.continuous.continuousAt.eventually
      ((chartAt B r).open_source.eventually_mem hx)] with y hy hxy
    exact (vertical_in_chart hf hxy _).mpr hy
  refine ⟨bracket_vertical_of_constant hf hx hH hY hp (proj Y hv), ?_⟩
  intro v hvx
  obtain ⟨T,ht,hT,htv⟩ := he v hvx
  have hTH := bracket_vertical_of_constant hf hx hT hH (proj T htv) hp
  have hYT := bracket_vertical_of_constant hf hx hY hT (proj Y hv) (proj T htv)
  have thg := (derivative_commutator hg hT hH).trans
    ((h₂.self_of_nhds _ hTH).trans (swap_two (val W x) _ _).symm)
  have yth := (derivative_commutator hh hY hT).trans
    ((h₁.self_of_nhds _ hYT).trans (swap_two (val W x) _ _).symm)
  have hgT : (fun y => val W y ![Y y,T y]) =ᶠ[𝓝 x] -(fun y => D E ℝ g y (T y)) := by
    filter_upwards [h₂,htv] with y hy hty
    exact (neg_eq_iff_eq_neg.mp (hy _ hty).symm)
  have hhT : (fun y => val W y ![T y,H y]) =ᶠ[𝓝 x] (fun y => D E ℝ h y (T y)) := by
    filter_upwards [h₁,htv] with y hy hty
    exact (swap_two _ _ _).trans (hy _ hty).symm
  have hhY : (fun y => val W y ![H y,Y y]) =ᶠ[𝓝 x] -(fun y => D E ℝ h y (Y y)) := by
    filter_upwards [h₁,hv] with y hy hvy
    exact (neg_eq_iff_eq_neg.mp (hy _ hvy).symm)
  have d : D E ℝ (fun y => val W y ![T y,H y]) x (Y x) =
      D E ℝ (fun y => D E ℝ h y (T y)) x (Y x) :=
    DFunLike.congr_fun (hhT.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))) (Y x)
  have eq := mixed_closed_cartan hs hc hH hY hT hv.self_of_nhds htv.self_of_nhds
  rw [neg_action (E := E) hgT (H x), d, neg_action (E := E) hhY (T x), ← yth, ← thg] at eq
  change (T x : E) = v at ht
  rw [← ht]
  linarith only [eq]

end NonlinearBKNMorphism.Coupling.Global
