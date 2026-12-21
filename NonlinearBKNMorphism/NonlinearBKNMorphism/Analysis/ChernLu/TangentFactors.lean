import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricDecomposition

/-!
# Infinitesimal irreducibility of the symmetric factors

Differentiate stability under the compact isotropy action. This
allows an irreducible real tangent factor to be specified by the
Lie algebra action. We retain the original homogeneous space.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)

local notation "V" => Y.model
local notation "o" => P.π 1

local instance : IsManifold 𝓘(ℝ,V) ∞ Y.carrier := Graphs.realBaseSmooth _ _

set_option maxHeartbeats 650000 in
theorem vertical_invariant {S : Submodule ℝ E}
    (hi : ∀ g : P.isotropy, ∀ x ∈ S, adjoint E (g:G) x ∈ S)
    {a : E} (ha : D E V P.π 1 a = 0) (x : E) (hx : x ∈ S) :
    commutator G a x ∈ S := by
  obtain ⟨σ,hs,he⟩ := P.localLift (o)
  let c := chartAt E (1:G)
  let q := c 1
  let d := (σ (o))⁻¹
  let T := fun z => adjoint E (σ (P.π (c.symm z)))⁻¹
  let U := fun (v z : E) => adjoint E (c.symm z) v
  let W := fun (v z : E) => T z (U v z)
  have hq : c.symm q = 1 := c.left_inv (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm q :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have hT (v : E) : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (fun t => adjoint E (σ t)⁻¹ v) (o) :=
    ((smooth_adjoint_apply (K := G) v) _).comp _ hs.inv
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ P.π 1 := P.smooth _
  have ht : ContDiffAt ℝ ∞ T q := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    have hb := (hT v).comp 1 hp
    rw [← hq] at hb
    exact (contMDiffAt_iff_contDiffAt.mp (hb.comp q hc)).contDiffWithinAt
  have ht₀ : T q = adjoint E d := by simp only [T,hq,d]
  have hu (v : E) : DifferentiableAt ℝ (U v) q :=
    (contMDiffAt_iff_contDiffAt.mp
      (((smooth_adjoint_apply (K := G) v) _).comp _ hc)).differentiableAt (by simp)
  have hw (v : E) : DifferentiableAt ℝ (W v) q :=
    (ht.differentiableAt (by simp)).clm_apply (hu v)
  have hd (v : E) : fderiv ℝ (U v) q a = commutator G a v :=
    coord_deriv ((smooth_adjoint_apply (K := G) v).mdifferentiable (by simp) 1) a
  have hz (v : E) : fderiv ℝ (fun z => T z v) q a = 0 := by
    let F := fun t => adjoint E (σ t)⁻¹ v
    have hF : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F (o) := (hT v).mdifferentiableAt (by simp)
    have hπ := hp.mdifferentiableAt (by simp)
    change fderiv ℝ ((F ∘ P.π) ∘ c.symm) q a = 0
    rw [coord_deriv (hF.comp 1 hπ),mfderiv_comp 1 hF hπ]
    change D V E F (o) (D E V P.π 1 a) = 0
    rw [ha,map_zero]
  have hdW (v : E) : fderiv ℝ (W v) q a = adjoint E d (commutator G a v) := by
    have h := (ht.differentiableAt (by simp)).hasFDerivAt
    have h₂ : fderiv ℝ (W v) q a =
        T q (fderiv ℝ (U v) q a) + fderiv ℝ (fun z => T z (U v q)) q a := by
      unfold W
      erw [(h.clm_apply (hu v).hasFDerivAt).fderiv,
        (h.clm_apply (hasFDerivAt_const (U v q) q)).fderiv]
      simp
    rw [h₂,ht₀,hz,add_zero,hd]
  have hv : ∀ᶠ z in 𝓝 q, W x z ∈ S := by
    have hh : ContinuousAt (P.π ∘ c.symm) q := (P.smooth _).continuousAt.comp hc.continuousAt
    have he' : P.π ∘ σ =ᶠ[𝓝 (P.π (c.symm q))] id := by rw [hq]; exact he
    filter_upwards [hh.eventually he'] with z hz
    let g := c.symm z
    let h := σ (P.π g)
    have hmem : h⁻¹ * g ∈ P.isotropy := by
      change P.π (h⁻¹ * g) = P.π 1
      rw [← P.translate_project,← show P.π h = P.π g from hz,
        P.translate_project,inv_mul_cancel]
    have he₁ := hi ⟨_,hmem⟩ x hx
    change adjoint E (h⁻¹ * g) x ∈ S at he₁
    rw [adjoint_mul_apply] at he₁
    exact he₁
  have _ : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  let Q := S.mkQ.toContinuousLinearMap
  have hQ : Q ∘ W x =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hv] with z hz
    exact (Submodule.Quotient.mk_eq_zero S).mpr hz
  have hh : fderiv ℝ (Q ∘ W x) q a = Q (fderiv ℝ (W x) q a) :=
    DFunLike.congr_fun (Q.hasFDerivAt.comp q (hw x).hasFDerivAt).fderiv a
  rw [hQ.fderiv_eq,fderiv_const_apply,zero_apply,hdW] at hh
  have hmem : adjoint E d (commutator G a x) ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hh.symm
  have hh' := hi ⟨σ (o),he.self_of_nhds⟩ _ hmem
  change adjoint E (σ (o)) (adjoint E (σ (o))⁻¹ (commutator G a x)) ∈ S at hh'
  rwa [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply] at hh'

omit [FiniteDimensional ℝ E] in
theorem adjoint_vertical (g : G) (hg : g ∈ P.isotropy)
    {a : E} (ha : D E V P.π 1 a = 0) : D E V P.π 1 (adjoint E g a) = 0 := by
  have hi : P.π g⁻¹ = P.π 1 := P.isotropy.inv_mem hg
  have h := P.generator_project a g⁻¹
  rw [inv_inv,hi,P.generator_center,ha] at h
  let t := P.translate g⁻¹
  let s := P.translate g
  have ht := ((P.invariant g⁻¹).choose_spec.1.mdifferentiable (by simp)) (o)
  have hs := ((P.invariant g).choose_spec.1.mdifferentiable (by simp)) (t (o))
  have he : s ∘ t = id := by
    funext y
    change P.translate g (P.translate g⁻¹ y) = y
    rw [← P.translate_mul,mul_inv_cancel,P.translate_one]
  have hm := mfderiv_comp (o) (f := t) (g := s) hs ht
  rw [he,mfderiv_id] at hm
  have h₀ (b : V) : b = D V V s (t (o)) (D V V t (o) b) := DFunLike.congr_fun hm b
  rw [h₀ (D E V P.π 1 (adjoint E g a)),show D V V t (o) _ = 0 from h.symm,map_zero]

theorem adjoint_horizontal (g : G) (hg : g ∈ P.isotropy)
    {x : E} (hx : x ∈ P.complement) : adjoint E g x ∈ P.complement := by
  intro a ha
  have h := killing_invariant g x (adjoint E g⁻¹ a)
  rw [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply,
    hx _ (P.adjoint_vertical _ (P.isotropy.inv_mem hg) ha)] at h
  exact h

/-- Direct sum of adjoint-stable ideals with irreducible tangent representations. -/
structure TangentFactors (P : HomogeneousOrbit G E η) (ι : Type*) [DecidableEq ι] where
  space : ι → Submodule ℝ E
  internal : DirectSum.IsInternal space
  stable : ∀ i (g : G), ∀ x ∈ space i, adjoint E g x ∈ space i
  irreducible : ∀ i (S : Submodule ℝ E), S ≤ space i ⊓ P.complement →
    (∀ a, D E Y.model P.π 1 a = 0 → ∀ x ∈ S, commutator G a x ∈ S) →
    S ≠ ⊥ → S = space i ⊓ P.complement

variable {ι : Type*} [DecidableEq ι] {P} (L : P.TangentFactors ι)

def TangentFactors.factors : P.Factors ι where
  space := L.space
  internal := L.internal
  stable := L.stable
  irreducible i := by
    refine ⟨fun g x hx => ⟨L.stable i g x hx.1,P.adjoint_horizontal g g.property hx.2⟩,?_⟩
    intro S hS h
    exact L.irreducible i S hS (fun _ ha _ hx => P.vertical_invariant h ha _ hx)

end NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit
