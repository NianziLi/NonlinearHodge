import NonlinearBKNMorphism.Analysis.HarmonicMaps.NormalMapOscillation

/-! G-harmonic metrics and Higgs bundles, proof of Theorem 5.16
(Donaldson and Corlette). This is the compact-image normalization step
for the time slices of the equivariant flow. Connectedness propagates
the local distance estimates along finite chains of coordinate balls.
The bounded-displacement theorem supplies one sequence in the centralizer
that works simultaneously on all compact subsets. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace ComplexFiberBundle.Analysis.HarmonicMaps
open ImageBounds

variable {G E V Γ S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace S] [ConnectedSpace S]

/-- Uniformly bounded distance from the basepoint propagates through
each coordinate neighborhood. The reachable set is clopen, and a
finite subcover turns the resulting local bounds into a compact bound. -/
private theorem compactDistances {c : ExpChart G E} {K : Subgroup G}
    {h : TangentMetric c K V} (m : CartanMetric c K h)
    (f : ℕ → S → G ⧸ K) (x₀ : S)
    (loc : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (f n x) (f n y) ≤ R)
    (D : Set S) (hD : IsCompact D) :
    ∃ R : ℝ, ∀ y ∈ D, ∀ n, m.d (f n x₀) (f n y) ≤ R := by
  classical
  let U := {y : S | ∃ R : ℝ, ∀ n, m.d (f n x₀) (f n y) ≤ R}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := loc x
    filter_upwards [hs] with y hy
    refine ⟨r+s,fun n => ?_⟩
    exact (m.triangle (f n x₀) (f n x) (f n y)).trans (add_le_add (hr n) (hy n))
  have cop : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨s,hs⟩ := loc x
    filter_upwards [hs] with y hy
    intro h
    obtain ⟨r,hr⟩ := h
    apply hx
    refine ⟨r+s,fun n => ?_⟩
    refine (m.triangle (f n x₀) (f n y) (f n x)).trans ?_
    rw [m.symmetric (f n y) (f n x)]
    exact add_le_add (hr n) (hy n)
  have cl : IsClosed U := isOpen_compl_iff.mp cop
  have hcl : IsClopen U := by constructor <;> assumption
  have hx₀ : x₀ ∈ U := ⟨0,fun n => (m.diag (f n x₀)).le⟩
  have allU : U = Set.univ := hcl.eq_univ ⟨x₀,hx₀⟩
  let W : ℝ → Set S := fun r => interior {y : S | ∀ n, m.d (f n x₀) (f n y) ≤ r}
  have cover : D ⊆ ⋃ r, W r := by
    intro x _
    have hx : x ∈ U := by rw [allU]; exact Set.mem_univ _
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := loc x
    refine Set.mem_iUnion.mpr ⟨r+s,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hs] with y hy
    intro n
    exact (m.triangle (f n x₀) (f n x) (f n y)).trans (add_le_add (hr n) (hy n))
  obtain ⟨t,ht⟩ := hD.elim_finite_subcover W (fun _ => isOpen_interior) cover
  obtain ⟨R,hR⟩ := t.finite_toSet.bddAbove
  refine ⟨R,?_⟩
  intro y hy n
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hrt,hy'⟩ := Set.mem_iUnion.mp hr
  have h : ∀ k, m.d (f k x₀) (f k y) ≤ r := interior_subset hy'
  exact (h n).trans (hR hrt)

/-- Compact image bounds after centralizer normalization.
Here S is the connected lifted domain, A presents its lifted metric,
and e is an orthonormal basis of the real coordinate model. The
CartanMetric fields are precisely the real-form and distance data used
by displacementCompactnessModuloCentralizer. Both tensor norms use the
centered coordinate expressions of the maps themselves. -/
theorem centralizerImageNormalization
    [Group Γ] [MulAction Γ S]
    {B ι : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [Fintype ι]
    (c : ExpChart G E) (K : Subgroup G) (h : TangentMetric c K V)
    (m : CartanMetric c K h) (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
    (A : SourceCoordinates S B) (e : OrthonormalBasis ι ℝ B)
    (f : ℕ → S → G ⧸ K)
    (smooth : ∀ n, SmoothMap m A (f n))
    (equivariant : ∀ n (γ : Γ) (x : S), f n (γ • x) = ρ γ • f n x)
    (bounded : ∀ D : Set S, IsCompact D → D.Nonempty →
      ∃ R : ℝ, ∀ n, ∀ x ∈ D, differentialNorm m A e (f n) x ≤ R) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      (∀ n, SmoothMap m A (fun x => z n • f n x)) ∧
      (∀ n (γ : Γ) (x : S), z n • f n (γ • x) = ρ γ • (z n • f n x)) ∧
      (∀ D : Set S, IsCompact D →
        IsCompact (closure (⋃ n : ℕ, (fun x => z n • f n x) '' D))) ∧
      (∀ n (x : S),
        differentialNorm m A e (fun y => z n • f n y) x = differentialNorm m A e (f n) x ∧
        tensionNorm m A e (fun y => z n • f n y) x = tensionNorm m A e (f n) x) := by
  classical
  let x₀ : S := Classical.choice (inferInstance : Nonempty S)
  have loc := localOscillation m A e f smooth bounded
  have distBound := compactDistances m f x₀ loc
  have displacements (γ : Γ) :
      ∃ R : ℝ, ∀ n : ℕ, m.d (f n x₀) (ρ γ • f n x₀) ≤ R := by
    obtain ⟨R,hR⟩ := distBound {γ • x₀} isCompact_singleton
    refine ⟨R,?_⟩
    intro n
    rw [← equivariant n γ x₀]
    exact hR _ (Set.mem_singleton _) n
  obtain ⟨z,hz,hbase⟩ := displacementCompactnessModuloCentralizer
    c K m.compactK m.span m.direct h ρ red m.d m.symmetric m.triangle
    m.invariant m.radial (fun n => f n x₀) displacements
  refine ⟨z,hz,?_,?_,?_,?_⟩
  · intro n
    exact translatedSmooth m A (f n) (smooth n) (z n)
  · intro n γ x
    have comm : z n * ρ γ = ρ γ * z n := by
      have hc := (Subgroup.mem_centralizer_iff.mp (hz n)) (ρ γ) ⟨γ,rfl⟩
      first | exact hc.symm | exact hc
    rw [equivariant n γ x, ← mul_smul, comm, mul_smul]
  · intro D hD
    obtain ⟨R,hR⟩ := distBound D hD
    let v : ℕ → G ⧸ K := fun n => z n • f n x₀
    let o : G ⧸ K := QuotientGroup.mk (1 : G)
    have hv (n : ℕ) : v n ∈ closure (Set.range v) :=
      subset_closure (Set.mem_range_self n)
    obtain ⟨q,_,hmax⟩ := hbase.exists_isMaxOn ⟨v 0,hv 0⟩ m.radiusContinuous.continuousOn
    refine (m.compactRadius (m.d o q + R)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_le m.radiusContinuous continuous_const))
    intro y hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := hn
    change m.d o (z n • f n x) ≤ m.d o q + R
    refine (m.triangle o (z n • f n x₀) (z n • f n x)).trans ?_
    rw [m.invariant]
    exact add_le_add (hmax (hv n)) (hR x hx n)
  · intro n x
    exact translatedNorms m A e (f n) (smooth n) (z n) x

end ComplexFiberBundle.Analysis.HarmonicMaps
end
