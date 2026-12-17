import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
noncomputable section

open Set
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {P E S T G ι κ η : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G]
    {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Li–Sheng, proof of Theorem 6.32. Use the given marking to transport
surface coordinates. The differentiable structure here is the transported
one, so the marking is the identity in corresponding coordinates. -/
def markedSurface (a : T ≃ₜ S) (D : Charts S (Fin 2 → ℝ) κ) :
    Charts T (Fin 2 → ℝ) κ where
  c k := a.toOpenPartialHomeomorph.trans (D.c k)
  cover t := by
    obtain ⟨k,hk⟩ := D.cover (a t)
    exact ⟨k, Set.mem_univ _, hk⟩
  change := by
    intro i j x hx hj
    have hy : a (a.symm ((D.c i).symm x)) ∈ (D.c j).source := hj.2
    rw [a.apply_symm_apply] at hy
    change ContDiffAt ℝ ∞ (fun y => D.c j (a (a.symm ((D.c i).symm y)))) x
    simp only [a.apply_symm_apply]
    exact D.change i j x hx.1 hy

/-- The orientation is unchanged in the transported coordinates. -/
theorem markedSurface_oriented (a : T ≃ₜ S) {D : Charts S (Fin 2 → ℝ) κ}
    (h : Oriented D) : Oriented (markedSurface a D) := by
  intro i j x hx hj
  have hy : a (a.symm ((D.c i).symm x)) ∈ (D.c j).source := hj.2
  rw [a.apply_symm_apply] at hy
  change 0 < LinearMap.det (fderiv ℝ
    (fun y => D.c j (a (a.symm ((D.c i).symm y)))) x).toLinearMap
  simp only [a.apply_symm_apply]
  exact h i j x hx.1 hy

/-- In the pullback by an isomorphism the second projection identifies
its total space with P. The new bundle projection is a⁻¹ ∘ π. -/
def markedPullbackAtlas (a : T ≃ₜ S) (A : Atlas P E S G ι) : Atlas P E T G ι where
  c := A.c
  cover := A.cover
  change := A.change
  π := a.symm ∘ A.π
  cπ := a.symm.continuous.comp A.cπ
  oπ := a.symm.isOpenMap.comp A.oπ
  sur := a.symm.surjective.comp A.sur
  R := A.R
  cR := A.cR
  fibers := by
    intro p q
    exact a.symm.injective.eq_iff.trans (A.fibers p q)
  tr := A.tr
  tr_target := A.tr_target
  tr_inv := A.tr_inv

/-- The actual fiber product identification underlying the atlas. -/
def markedPullbackTotal (a : T ≃ₜ S) (A : Atlas P E S G ι) :
    P ≃ₜ {q : T × P // a q.1 = A.π q.2} where
  toFun p := ⟨((markedPullbackAtlas a A).π p, p), a.apply_symm_apply (A.π p)⟩
  invFun q := q.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t,p⟩,ht⟩
    apply Subtype.ext
    change (a.symm (A.π p), p) = (t,p)
    change a t = A.π p at ht
    rw [← ht, a.symm_apply_apply]
  continuous_toFun :=
    ((markedPullbackAtlas a A).cπ.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- Pull back the local principal trivializations, including their group
coordinates and both smoothness conditions. -/
theorem markedPullback_principal (a : T ≃ₜ S)
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}
    (h : Principal A D H) :
    Principal (markedPullbackAtlas a A) (markedSurface a D) H := by
  refine ⟨h.joint, h.unit, h.act, h.free, ?_, ?_⟩
  · intro i k x hx hk
    have hy : a (a.symm (A.π ((A.c i).symm x))) ∈ (D.c k).source := hk.2
    rw [a.apply_symm_apply] at hy
    change ContDiffAt ℝ ∞ (fun y => D.c k (a (a.symm (A.π ((A.c i).symm y))))) x
    simp only [a.apply_symm_apply]
    exact h.projection i k x hx hy
  · intro t
    obtain ⟨C⟩ := h.patches (a t)
    refine ⟨{
      V := a ⁻¹' C.V
      op := C.op.preimage a.continuous
      mem := C.mem
      σ := C.σ ∘ a
      ρ := C.ρ
      projects := ?_
      trivial := ?_
      inverse := ?_
      cont := C.cont.comp a.continuous.continuousOn (fun _ hu => hu)
      contGroup := ?_
      smooth := ?_
      coSmooth := ?_ }⟩
    · intro u hu
      change a.symm (A.π (C.σ (a u))) = u
      rw [C.projects (a u) hu, a.symm_apply_apply]
    · intro p hp
      change a (a.symm (A.π p)) ∈ C.V at hp
      change A.R (C.ρ p) (C.σ (a (a.symm (A.π p)))) = p
      rw [a.apply_symm_apply] at hp ⊢
      exact C.trivial p hp
    · intro u hu g
      exact C.inverse (a u) hu g
    · apply C.contGroup.mono
      intro p hp
      change a (a.symm (A.π p)) ∈ C.V at hp
      rw [a.apply_symm_apply] at hp
      exact hp
    · intro k j i y z hy hz hs hi
      change a (a.symm ((D.c k).symm y)) ∈ C.V at hs
      change A.R ((H.c j).symm z) (C.σ (a (a.symm ((D.c k).symm y)))) ∈
        (A.c i).source at hi
      change ContDiffAt ℝ ∞ (fun q : (Fin 2 → ℝ) × Z =>
        A.c i (A.R ((H.c j).symm q.2) (C.σ (a (a.symm ((D.c k).symm q.1)))))) (y,z)
      simp only [a.apply_symm_apply] at hs hi ⊢
      exact C.smooth k j i y z hy.1 hz hs hi
    · intro i j x hx hs hj
      change a (a.symm (A.π ((A.c i).symm x))) ∈ C.V at hs
      rw [a.apply_symm_apply] at hs
      exact C.coSmooth i j x hx hs hj

/-- Li–Sheng, marked comparison in the proof of Theorem 6.32.
In the fiber product coordinates supplied by `markedPullbackTotal`,
the second projection is the identity on principal total-space charts.
Consequently its differential preserves the relative form coefficients,
including horizontality and adjoint equivariance, and the same adapted
holomorphic charts work for the whole parameter family. -/
theorem markedPullback_holomorphicPair (a : T ≃ₜ S)
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}
    {e : η} {m : ℕ} {U : Set (Fin m → ℂ)}
    {K : ι → (Fin m → ℂ) × E → (Fin m → ℂ) →L[ℝ] E}
    {J : ι → (Fin m → ℂ) × E → E →L[ℝ] E}
    {Φ : ι → (Fin m → ℂ) × E → E →L[ℝ] Z}
    (surface : Oriented D) (pr : Principal A D H)
    (h : HolomorphicPair A F U K J Φ)
    (action : HolomorphicAction F A H U K J Φ)
    (higgs : PrincipalHiggs A H e U Φ) :
    Oriented (markedSurface a D) ∧
    Principal (markedPullbackAtlas a A) (markedSurface a D) H ∧
    HolomorphicPair (markedPullbackAtlas a A) F U K J Φ ∧
    HolomorphicAction F (markedPullbackAtlas a A) H U K J Φ ∧
    PrincipalHiggs (markedPullbackAtlas a A) H e U Φ := by
  refine ⟨markedSurface_oriented a surface, markedPullback_principal a pr,
    ?_, action, higgs⟩
  exact ⟨h.op, h.smooth, h.transition, h.formOverlap, h.rightHolomorphic, h.coordinates⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {P E S T G ι κ η : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Complex curve coordinates transported by the marking. -/
def markedCurveCharts (a : T ≃ₜ S) (c : κ → OpenPartialHomeomorph S ℂ) :
    κ → OpenPartialHomeomorph T ℂ :=
  fun k => a.toOpenPartialHomeomorph.trans (c k)

lemma markedCurveCharts_target (a : T ≃ₜ S)
    (c : κ → OpenPartialHomeomorph S ℂ) (k : κ) :
    (markedCurveCharts a c k).target = (c k).target := by
  ext z
  constructor
  · intro hz
    exact hz.1
  · intro hz
    exact ⟨hz, Set.mem_univ _⟩

/-- Local holomorphic section of a reduction to L. The fiber equality
identifies the entire reduced fiber with the right L-orbit of the section.
The last equation is complex linearity of the section differential in
real coordinates on the principal total space. -/
def ReductionSection (A : Atlas P E S G ι)
    (c : OpenPartialHomeomorph S ℂ) (J : ι → E → E →L[ℝ] E)
    (L : Subgroup G) (R : Set P) (V : Set ℂ) (σ : ℂ → P) : Prop :=
  V ⊆ c.target ∧ ContinuousOn σ V ∧
  (∀ z ∈ V, ∀ p : P, (p ∈ R ∧ A.π p = c.symm z) ↔
    ∃ g : L, A.R (g : G) (σ z) = p) ∧
  ∀ z ∈ V, ∀ i, σ z ∈ (A.c i).source →
    DifferentiableAt ℝ ((A.c i) ∘ σ) z ∧
    ∀ v : ℂ, fderiv ℝ ((A.c i) ∘ σ) z (Complex.I * v) =
      J i (A.c i (σ z)) (fderiv ℝ ((A.c i) ∘ σ) z v)

omit [TopologicalSpace G] in
lemma markedPullback_reductionSection (a : T ≃ₜ S)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (J : ι → E → E →L[ℝ] E) (L : Subgroup G) (R : Set P)
    (k : κ) (V : Set ℂ) (σ : ℂ → P) :
    ReductionSection (markedPullbackAtlas a A) (markedCurveCharts a c k) J L R V σ ↔
      ReductionSection A (c k) J L R V σ := by
  have proj (p : P) (z : ℂ) :
      (markedPullbackAtlas a A).π p = (markedCurveCharts a c k).symm z ↔
        A.π p = (c k).symm z := by
    change a.symm (A.π p) = a.symm ((c k).symm z) ↔ _
    exact a.symm.injective.eq_iff
  simp only [ReductionSection, markedCurveCharts_target, proj]; rfl

/-- Tangent vectors to a subgroup at the identity, in the identity
coordinates used for the principal Higgs field. -/
def subgroupVelocities (H : Charts G Z η) (e : η) (L : Subgroup G) : Set Z :=
  {w | ∃ γ : ℝ → G, γ 0 = 1 ∧ ContinuousAt γ 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ L) ∧
    HasDerivAt (fun t => H.c e (γ t)) w 0}

/-- The complex Lie algebra in identity coordinates. For complex
subgroups the real curve velocities already form a complex subspace.
Taking their complex span makes scalar invariance explicit. -/
def subgroupLie (H : Charts G Z η) (e : η) (L : Subgroup G) : Submodule ℂ Z :=
  Submodule.span ℂ (subgroupVelocities H e L)

/-- A holomorphic reduction on a fixed curve is Higgs invariant when
its basic Higgs form takes values in the Lie algebra of the subgroup
at every point of the reduction. This applies to parabolics and Levis. -/
def InvariantReduction (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (H : Charts G Z η) (e : η)
    (J : ι → E → E →L[ℝ] E) (Φ : ι → E → E →L[ℝ] Z)
    (L : Subgroup G) (R : Set P) : Prop :=
  (∀ k x, x ∈ (c k).target → ∃ (V : Set ℂ) (σ : ℂ → P),
    IsOpen V ∧ x ∈ V ∧ ReductionSection A (c k) J L R V σ) ∧
  ∀ p ∈ R, ∀ i, p ∈ (A.c i).source → ∀ v : E,
    Φ i (A.c i p) v ∈ subgroupLie H e L

/-- Li–Sheng, proof of Theorem 6.32, transport of invariant reductions.
Under the second projection from the pullback total space, the reduced
subbundle is the same subset of P. This also preserves inclusions of
reductions and hence compatibility with a chosen Levi subgroup. -/
theorem markedPullback_invariantReduction (a : T ≃ₜ S)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (J : ι → E → E →L[ℝ] E)
    (Φ : ι → E → E →L[ℝ] Z) (L : Subgroup G) (R : Set P) :
    InvariantReduction (markedPullbackAtlas a A) (markedCurveCharts a c) H e J Φ L R ↔
      InvariantReduction A c H e J Φ L R := by
  simp only [InvariantReduction, markedCurveCharts_target,
    markedPullback_reductionSection]; rfl

/-- A meromorphic section of the character line is written as an
inverse-character-equivariant scalar function on the reduction. In
local holomorphic frames its coefficient is a power of the centered
curve coordinate times a nowhere vanishing holomorphic function.
The integer n records zeros positively and poles negatively. -/
def CharacterDivisor (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (J : ι → E → E →L[ℝ] E)
    (L : Subgroup G) (R : Set P) (χ : L →* Units ℂ)
    (n : S → ℤ) (f : P → ℂ) : Prop :=
  (∀ p ∈ R, ∀ g : L, f (A.R (g : G) p) = (χ g : ℂ)⁻¹ * f p) ∧
  ∀ k x, x ∈ (c k).target →
    ∃ (V : Set ℂ) (σ : ℂ → P) (h : ℂ → ℂ),
      IsOpen V ∧ x ∈ V ∧ ReductionSection A (c k) J L R V σ ∧
      DifferentiableOn ℂ h V ∧ (∀ z ∈ V, h z ≠ 0) ∧
      ∀ z ∈ V, z ≠ x ∨ n ((c k).symm x) = 0 →
        f (σ z) = (z - x) ^ (n ((c k).symm x)) * h z

omit [TopologicalSpace G] in
lemma markedPullback_characterDivisor (a : T ≃ₜ S)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (J : ι → E → E →L[ℝ] E) (L : Subgroup G) (R : Set P)
    (χ : L →* Units ℂ) (n : S → ℤ) (f : P → ℂ) :
    CharacterDivisor (markedPullbackAtlas a A) (markedCurveCharts a c) J L R χ
      (n ∘ a) f ↔ CharacterDivisor A c J L R χ n f := by
  have ord (k : κ) (x : ℂ) :
      (n ∘ a) ((markedCurveCharts a c k).symm x) = n ((c k).symm x) := by
    change n (a (a.symm ((c k).symm x))) = _
    rw [a.apply_symm_apply]
  simp only [CharacterDivisor, markedCurveCharts_target,
    markedPullback_reductionSection, ord]; rfl

/-- Total degree of a finite divisor, including the zero divisor. -/
def DivisorTotal {X : Type*} (n : X → ℤ) (d : ℤ) : Prop :=
  ∃ B : Finset X, (∀ x, n x ≠ 0 → x ∈ B) ∧ (∑ x ∈ B, n x) = d

lemma DivisorTotal.pullback (a : T ≃ₜ S) {n : S → ℤ} {d : ℤ}
    (hn : DivisorTotal n d) : DivisorTotal (n ∘ a) d := by
  obtain ⟨B, hB, hd⟩ := hn
  refine ⟨B.map a.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · intro t ht
    exact Finset.mem_map.mpr ⟨a t, hB (a t) ht, a.symm_apply_apply t⟩
  · rw [Finset.sum_map]
    change (∑ s ∈ B, n (a (a.symm s))) = d
    simpa only [a.apply_symm_apply] using hd

/-- The degree of a character line computed from a nonzero meromorphic
section and its finite divisor. -/
def HasCharacterDegree (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (J : ι → E → E →L[ℝ] E)
    (L : Subgroup G) (R : Set P) (χ : L →* Units ℂ) (d : ℤ) : Prop :=
  ∃ (n : S → ℤ) (f : P → ℂ), DivisorTotal n d ∧ CharacterDivisor A c J L R χ n f

omit [TopologicalSpace G] in
/-- Transport of character degrees in the stability
criterion. Both directions transport the actual equivariant section.
The inverse marking reindexes its divisor without changing the sum. -/
theorem markedPullback_characterDegree (a : T ≃ₜ S)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (J : ι → E → E →L[ℝ] E) (L : Subgroup G) (R : Set P)
    (χ : L →* Units ℂ) (d : ℤ) :
    HasCharacterDegree (markedPullbackAtlas a A) (markedCurveCharts a c) J L R χ d ↔
      HasCharacterDegree A c J L R χ d := by
  constructor
  · rintro ⟨n, f, hn, hf⟩
    refine ⟨n ∘ a.symm, f, DivisorTotal.pullback a.symm hn, ?_⟩
    apply (markedPullback_characterDivisor a A c J L R χ (n ∘ a.symm) f).mp
    have back : (n ∘ a.symm) ∘ a = n := by
      funext t
      exact congrArg n (a.symm_apply_apply t)
    rw [back]
    exact hf
  · rintro ⟨n, f, hn, hf⟩
    exact ⟨n ∘ a, f, DivisorTotal.pullback a hn,
      (markedPullback_characterDivisor a A c J L R χ n f).mpr hf⟩

/-- A proper parabolic and a Levi factor specified by a holomorphic
cocharacter of the complex semisimple group. The parabolic consists
of elements whose conjugates have a limit at zero. The Levi is the
centralizer of the cocharacter. Its value at zero is unused. -/
def ParabolicLevi (H : Charts G Z η) (L M : Subgroup G) : Prop :=
  L ≠ ⊤ ∧ M ≤ L ∧ ∃ μ : ℂ → G,
    μ 1 = 1 ∧
    (∀ z : ℂ, z ≠ 0 → ∀ w : ℂ, w ≠ 0 → μ (z * w) = μ z * μ w) ∧
    (∀ z : ℂ, z ≠ 0 → ContinuousAt μ z ∧
      ∀ i, μ z ∈ (H.c i).source → DifferentiableAt ℂ ((H.c i) ∘ μ) z) ∧
    (∀ g : G, g ∈ L ↔ ∃ h : G,
      Tendsto (fun z : ℂ => μ z * g * (μ z)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 h)) ∧
    (∀ g : G, g ∈ M ↔ ∀ z : ℂ, z ≠ 0 → μ z * g = g * μ z)

/-- The character of the determinant of the parabolic Lie algebra
under its adjoint action. Restriction is expressed on actual vectors
of the complex Lie subspace. -/
def ParabolicDeterminant (H : Charts G Z η) (e : η) (L : Subgroup G)
    (χ : L →* Units ℂ) : Prop :=
  ∀ g : L, ∃ D : subgroupLie H e L →ₗ[ℂ] subgroupLie H e L,
    (∀ v : subgroupLie H e L, (D v : Z) = adjointAt H e (g : G) (v : Z)) ∧
    LinearMap.det D = (χ g : ℂ)

/-- Degree of the adjoint bundle of the parabolic reduction, computed
using its determinant character. -/
def HasParabolicDegree (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (H : Charts G Z η) (e : η)
    (J : ι → E → E →L[ℝ] E) (L : Subgroup G) (R : Set P) (d : ℤ) : Prop :=
  ∃ χ : L →* Units ℂ, ParabolicDeterminant H e L χ ∧
    HasCharacterDegree A c J L R χ d

/-- The adjoint-degree criterion for stability of a principal Higgs
bundle on a curve. The sign is negative for the parabolic Lie algebra,
dual to the positive degree convention for the relative tangent bundle
of the flag fibration. -/
def HiggsStable (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (H : Charts G Z η) (e : η)
    (J : ι → E → E →L[ℝ] E) (Φ : ι → E → E →L[ℝ] Z) : Prop :=
  ∀ L M : Subgroup G, ParabolicLevi H L M → ∀ R : Set P,
    InvariantReduction A c H e J Φ L R →
    ∃ d : ℤ, HasParabolicDegree A c H e J L R d ∧ d < 0

/-- The semistability inequalities together with the Levi splitting
criterion for polystability. For a degree-zero invariant parabolic
reduction the invariant Levi reduction must lie inside that reduction. -/
def HiggsPolystable (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (H : Charts G Z η) (e : η)
    (J : ι → E → E →L[ℝ] E) (Φ : ι → E → E →L[ℝ] Z) : Prop :=
  ∀ L M : Subgroup G, ParabolicLevi H L M → ∀ R : Set P,
    InvariantReduction A c H e J Φ L R →
    ∃ d : ℤ, HasParabolicDegree A c H e J L R d ∧ d ≤ 0 ∧
      (d = 0 → ∃ B : Set P, B ⊆ R ∧ InvariantReduction A c H e J Φ M B)

lemma invariantReduction_rescale {t : ℂ} (ht : t ≠ 0)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (J : ι → E → E →L[ℝ] E)
    (Φ : ι → E → E →L[ℝ] Z) (L : Subgroup G) (R : Set P) :
    InvariantReduction A c H e J (fun i x => t • Φ i x) L R ↔
      InvariantReduction A c H e J Φ L R := by
  have cancel (z : Z) : t • z ∈ subgroupLie H e L ↔ z ∈ subgroupLie H e L := by
    constructor
    · intro hz
      have h := (subgroupLie H e L).smul_mem t⁻¹ hz
      simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using h
    · exact fun hz => (subgroupLie H e L).smul_mem t hz
  simp only [InvariantReduction, smul_apply, cancel]

/-- Li–Sheng, proof of Theorem 6.32, stability under marked transport.
The determinant degree, the zero-degree case and the inclusion of the
Levi reduction are preserved in both directions. A nonzero change of
Higgs normalization, in particular the joint coordinate factor 2i,
does not change either criterion. -/
theorem markedPullback_stability (a : T ≃ₜ S)
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (J : ι → E → E →L[ℝ] E)
    (Φ : ι → E → E →L[ℝ] Z) {t : ℂ} (ht : t ≠ 0) :
    (HiggsStable (markedPullbackAtlas a A) (markedCurveCharts a c) H e J
      (fun i x => t • Φ i x) ↔ HiggsStable A c H e J Φ) ∧
    (HiggsPolystable (markedPullbackAtlas a A) (markedCurveCharts a c) H e J
      (fun i x => t • Φ i x) ↔ HiggsPolystable A c H e J Φ) := by
  constructor <;>
    simp only [HiggsStable, HiggsPolystable, HasParabolicDegree,
      markedPullback_characterDegree, invariantReduction_rescale ht,
      markedPullback_invariantReduction]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

end
noncomputable section

open Set
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {P E S T G ι κ η : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G]
    {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fixed curve represented in the real atlas on one prescribed
smooth principal bundle P. The group action on P and the identification
of the coefficient space with its Lie algebra are held fixed. -/
structure FixedTensor (ι E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  J : ι → E → E →L[ℝ] E
  Φ : ι → E → E →L[ℝ] Z

def projectsHolomorphically (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (J : ι → E → E →L[ℝ] E) : Prop :=
  ∀ i k x, x ∈ (A.c i).target → A.π ((A.c i).symm x) ∈ (c k).source →
    let π := fun z => c k (A.π ((A.c i).symm z))
    DifferentiableAt ℝ π x ∧ Function.Surjective (fderiv ℝ π x) ∧
      ∀ w, fderiv ℝ π x (J i x w) = Complex.I * fderiv ℝ π x w

omit [Group G] [TopologicalSpace G] in
/-- Under the second projection of the geometric fiber product the
projection is a⁻¹ ∘ π. Its differential has exactly the same coordinate
formula in the transported atlas on the curve. -/
lemma markedProjection (a : T ≃ₜ S) (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (J : ι → E → E →L[ℝ] E) :
    projectsHolomorphically (markedPullbackAtlas a A) (markedCurveCharts a c) J ↔
      projectsHolomorphically A c J := by
  have src (k : κ) (x : E) (i : ι) :
      (markedPullbackAtlas a A).π (((markedPullbackAtlas a A).c i).symm x) ∈
        (markedCurveCharts a c k).source ↔ A.π ((A.c i).symm x) ∈ (c k).source := by
    change a.symm (A.π ((A.c i).symm x)) ∈ univ ∧
        a (a.symm (A.π ((A.c i).symm x))) ∈ (c k).source ↔ _
    simp only [mem_univ,true_and,a.apply_symm_apply]
  have coord (k : κ) (x : E) (i : ι) :
      markedCurveCharts a c k ((markedPullbackAtlas a A).π
        (((markedPullbackAtlas a A).c i).symm x)) = c k (A.π ((A.c i).symm x)) := by
    change c k (a (a.symm (A.π ((A.c i).symm x)))) = _
    rw [a.apply_symm_apply]
  simp only [projectsHolomorphically,src,coord]
  rfl

/-- A parameter space of dimension zero specializes the geometric
definitions used by the principal Higgs orbit derivative. -/
def fixedPair (A : Atlas P E S G ι) (H : Charts G Z η) (e : η)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : FixedTensor ι E Z) : Prop :=
  let U : Set (Fin 0 → ℂ) := univ
  let K : ι → (Fin 0 → ℂ) × E → (Fin 0 → ℂ) →L[ℝ] E := 0
  let J := fun i (p : (Fin 0 → ℂ) × E) => u.J i p.2
  let Φ := fun i (p : (Fin 0 → ℂ) × E) => u.Φ i p.2
  HolomorphicPair A F U K J Φ ∧ HolomorphicAction F A H U K J Φ ∧ PrincipalHiggs A H e U Φ

def stablePair (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : FixedTensor ι E Z) : Prop :=
  fixedPair A H e F u ∧ projectsHolomorphically A c u.J ∧ HiggsStable A c H e u.J u.Φ

lemma markedPair (a : T ≃ₜ S) (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : FixedTensor ι E Z) :
    stablePair (markedPullbackAtlas a A) (markedCurveCharts a c) H e F u ↔
      stablePair A c H e F u := by
  have st := (markedPullback_stability a A c H e u.J u.Φ (t := 1) one_ne_zero).1
  simp only [one_smul] at st
  rw [stablePair,stablePair,markedProjection,st]
  apply and_congr_left'
  constructor <;> rintro ⟨h,h₁,h₂⟩ <;>
    exact ⟨⟨h.op,h.smooth,h.transition,h.formOverlap,h.rightHolomorphic,h.coordinates⟩,h₁,h₂⟩

def transportsTensor (A : Atlas P E S G ι) (u v : FixedTensor ι E Z) (g : P ≃ₜ P) : Prop :=
  ∀ i j x, x ∈ (A.c i).target → g ((A.c i).symm x) ∈ (A.c j).source →
    let f := fun y => A.c j (g ((A.c i).symm y))
    ContDiffAt ℝ ∞ f x ∧ ∀ w, fderiv ℝ f x (u.J i x w) = v.J j (f x) (fderiv ℝ f x w) ∧
      u.Φ i x w = v.Φ j (f x) (fderiv ℝ f x w)

/-- Actual gauge isomorphism intertwining the two complex structures
and relative Higgs forms. Since g is equivariant and bijective, so is
its inverse. Both coordinate formulas are supplied for symmetry. -/
def gaugeIso (A : Atlas P E S G ι) (u v : FixedTensor ι E Z) : Prop :=
  ∃ g : P ≃ₜ P, (∀ p, A.π (g p) = A.π p) ∧ (∀ p r, g (A.R r p) = A.R r (g p)) ∧
    transportsTensor A u v g ∧ transportsTensor A v u g.symm

omit [Group G] [TopologicalSpace G] in
lemma markedGauge (a : T ≃ₜ S) (A : Atlas P E S G ι) (u v : FixedTensor ι E Z) :
    gaugeIso (markedPullbackAtlas a A) u v ↔ gaugeIso A u v := by
  have proj (p q : P) : (markedPullbackAtlas a A).π p = (markedPullbackAtlas a A).π q ↔
      A.π p = A.π q := a.symm.injective.eq_iff
  simp only [gaugeIso,proj]
  rfl

def stableClasses (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  Quot (fun u v : Subtype (stablePair A c H e F) => gaugeIso A u.val v.val)

/-- Pullback through an isomorphism, on stable isomorphism classes
in a given smooth topological branch. The two induced maps are mutual
inverses; both use the fiber product's second projection. -/
def markedClassEquiv (a : T ≃ₜ S) (A : Atlas P E S G ι)
    (c : κ → OpenPartialHomeomorph S ℂ) (H : Charts G Z η)
    (e : η) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    stableClasses A c H e F ≃
    stableClasses (markedPullbackAtlas a A) (markedCurveCharts a c) H e F where
  toFun := Quot.lift (fun u : Subtype (stablePair A c H e F) =>
    Quot.mk _ ⟨u.val,(markedPair a A c H e F _).mpr u.property⟩)
    (fun _ _ h => Quot.sound ((markedGauge a A _ _).mpr h))
  invFun := Quot.lift (fun u : Subtype
      (stablePair (markedPullbackAtlas a A) (markedCurveCharts a c) H e F) =>
    Quot.mk _ ⟨u.val,(markedPair a A c H e F _).mp u.property⟩)
    (fun _ _ h => Quot.sound ((markedGauge a A _ _).mp h))
  left_inv := by intro x; refine Quot.inductionOn x ?_; intro u; rfl
  right_inv := by intro x; refine Quot.inductionOn x ?_; intro u; rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
