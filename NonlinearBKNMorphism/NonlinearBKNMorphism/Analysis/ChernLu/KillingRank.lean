import NonlinearBKNMorphism.Analysis.ChernLu.TangentFactors

/-!
# Intrinsic rank and the Cartan complement

Rescaling the simple factors leaves the orthogonal complement of
the stabilizer unchanged. We express rank directly using the Killing
form and the Lie bracket, independently of the metric normalization.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

namespace CartanPair

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {p : E →L[ℝ] V} (A : CartanPair G p) (hd : Closed G p)

theorem invariant_vertical {S : Submodule ℝ V} (hs : (A.curvature hd).Invariant S)
    {a : E} (x : V) (hx : x ∈ S) : p (commutator G a (A.i x)) ∈ S := by
  rw [← S.orthogonal_orthogonal]
  intro y hy
  have he : ⟪A.op x y x,y⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (S.inner_left_of_mem_orthogonal (hs.op_mem x y x hx) hy)
  have hc := A.commute he
  rw [← A.metric,A.symmetric,← bracket_apply,A.assoc,bracket_apply,hc,map_zero]

theorem invariant_of_op {S : Submodule ℝ V}
    (hs : ∀ a b x, x ∈ S → A.op a b x ∈ S) : (A.curvature hd).Invariant S := by
  intro a b x hx t
  let T : Submodule ℝ (V →L[ℝ] V) := {
    carrier := {L | ∀ y ∈ S, L y ∈ S}
    zero_mem' := fun _ _ => S.zero_mem
    add_mem' := fun h k y hy => S.add_mem (h y hy) (k y hy)
    smul_mem' := fun r _ h y hy => S.smul_mem r (h y hy) }
  have he : NormedSpace.exp (t • A.op a b) ∈ T := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    apply tsum_mem T.isClosed_of_finiteDimensional
    intro n
    apply T.smul_mem
    induction n with
    | zero =>
      rw [pow_zero]
      exact fun _ hy => hy
    | succ n ih =>
      rw [pow_succ']
      intro y hy
      exact S.smul_mem t (hs a b _ (ih y hy))
  exact he x hx

end CartanPair

namespace HomogeneousOrbit

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

/-- Largest real dimension of an abelian subspace in k-perpendicular. -/
def rank : ℕ := sSup {n : ℕ | ∃ S : Submodule ℝ E, S ≤ P.complement ∧
    (∀ a ∈ S, ∀ b ∈ S, commutator G a b = 0) ∧ Module.finrank ℝ S = n}

variable {ι : Type*} [Fintype ι] (W : KillingWeights G E ι) (hm : W.Induces P hη)

include hd hG hk in
theorem complement_iff (x : E) : x ∈ P.complement ↔
    ∀ b, P.projection hη b = 0 → W.form x b = 0 := by
  have hs (a : E) (ha : a ∈ P.complement) (b : E) (hb : P.projection hη b = 0) :
      W.form a b = 0 := by
    rw [W.formula]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (.inr ?_)
    exact P.centroid_horizontal hη hd hG (W.equivariant i) ha _
      ((P.vertical_iff hη _).mp (P.centroid_vertical hη hd hG (W.equivariant i) hb))
  refine ⟨hs x,?_⟩
  intro hx
  have hneg (a : E) (h : P.projection hη a = 0) (h₀ : a ≠ 0) : killing G E a a < 0 :=
    P.killing_negative hG hk a ((P.vertical_iff hη a).mp h) h₀
  obtain ⟨y,hy,hy'⟩ := horizontal_rep (P.projection hη) (killing G E) hneg x
  have hy₀ : y ∈ P.complement := fun b hb => hy' b ((P.vertical_iff hη b).mpr hb)
  have hv₀ : P.projection hη (x-y) = 0 := by rw [map_sub,hy,sub_self]
  have eq : x = y := by
    by_contra h
    apply (W.negative P hη hd hG hk _ hv₀ (sub_ne_zero.mpr h)).ne
    rw [map_sub W.form,sub_apply,hx _ hv₀,hs _ hy₀ _ hv₀,sub_zero]
  exact eq.symm ▸ hy₀

theorem metric_rank : (W.metric P hη hd hG hk hm).rank = P.rank := by
  unfold OrbitMetric.rank rank
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨S,hs,hc,he⟩
    exact ⟨S,fun a ha => (P.complement_iff hη hd hG hk W _).mpr (hs a ha),hc,he⟩
  · rintro ⟨S,hs,hc,he⟩
    exact ⟨S,fun a ha => (P.complement_iff hη hd hG hk W _).mp (hs ha),hc,he⟩

theorem lift_complement (v : Model Y.model) :
    (W.metric P hη hd hG hk hm).lift v ∈ P.complement := by
  let M := W.metric P hη hd hG hk hm
  apply (P.complement_iff hη hd hG hk W _).mpr
  intro b hb
  change M.B (M.lift v) b = 0
  rw [M.metric,hb,inner_zero_right]

theorem lift_of_complement {x : E} (hx : x ∈ P.complement) :
    (W.metric P hη hd hG hk hm).lift (P.projection hη x) = x :=
  (W.metric P hη hd hG hk hm).lift_projection x ((P.complement_iff hη hd hG hk W x).mp hx)

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
