import ComplexFiberBundle.Topology.Surfaces.FlatSurfaceClassLiftedRelator
import ComplexFiberBundle.Topology.Surfaces.MarkedCellularClass
import ComplexFiberBundle.Topology.Surfaces.WordPolygonEquivalence
import ComplexFiberBundle.Geometry.WeilCriterion.LiftedRelatorTorsion

/-!
# Flat Characteristic Class is Torsion (Lemma 3.23)

For a compact connected Riemann surface `S`, a connected complex reductive Lie
group `G` (modeled as a finite central quotient of `(ℂˣ)^r × S'` with semisimple
`S'`), and any flat principal `G`-bundle `Z` over `S`, the Ramanathan
characteristic class `c(Z) ∈ π₁(G, 1)` exists, is uniquely determined for every
basepoint frame, and has finite order.
-/

noncomputable section
open Filter Function Set Topology
open scoped unitInterval ContDiff Manifold Topology
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open ComplexFiberBundle.Algebra.LieGroups
open NonlinearHodge NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching

namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private def translateSection {S G ι X : Type} [TopologicalSpace S] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Z : FiberBundleCore ι S G}
    [TopologicalSpace X] (principal : PrincipalChanges Z)
    (h : C(X, Z.TotalSpace)) (a : G) : C(X, Z.TotalSpace) :=
  ⟨fun x => actRight Z (h x) a, continuous_actRight Z principal h (ContinuousMap.const X a)⟩

/-- Changing the vertex frame conjugates the clutching transition; its lifted
endpoint in the universal cover is unchanged because the covering kernel is central. -/
theorem any_frame_endpoint {S G ι U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SimplyConnectedSpace U]
    {q : U →* G}
    (d : Descent Z s) (P : Presentation s g)
    (principal : PrincipalChanges Z) (hq : IsCoveringMap q)
    {v : Z.TotalSpace} (hv : Z.proj v = s)
    (c : FundamentalGroup G 1) (hc : Characteristic Z v P c)
    (w : Letter g → U) (hw : ∀ i, q (w i) = d.ρ (loop (P.α i))) :
    (endpointKernelEquiv q hq c).val = FreeGroup.lift w (relator g) := by
  obtain ⟨f, ⟨e, he, M, _⟩, l, hl, rfl⟩ := hc
  let a := difference Z v (d.σ d.x₀)
  have ha : actRight Z v a = d.σ d.x₀ :=
    difference_spec Z (hv.trans ((d.horizontal.1 _).trans d.hx₀).symm)
  let f' : C(Circle, G) := ⟨fun t => a⁻¹ * f t * a, by fun_prop⟩
  let hm : Matching Z (d.σ d.x₀) P e f' := by
    refine ⟨translateSection principal M.τ a, translateSection principal M.δ a,
      fun y => (right_proj Z _ a).trans (M.graph_proj y), ?_,
      fun z => (right_proj Z _ a).trans (M.disk_proj z), ?_, ?_⟩
    · change actRight Z _ a = _
      rw [M.base, ha]
    · change actRight Z _ a = _
      rw [M.corner, ha]
    · intro t y h
      change actRight Z (actRight Z _ a) (a⁻¹ * f t * a) = actRight Z _ a
      rw [← M.on_rim t y h, right_assoc, right_assoc, ← mul_assoc, mul_inv_cancel_left]
  obtain ⟨r, hr⟩ := transition_endpoint d P e he principal hq hm w hw
  obtain ⟨b, hb⟩ := groupCoverSurjective q hq a
  let z := FreeGroup.lift w (relator g)
  have hz : q z = q 1 := by
    change q (FreeGroup.lift w (relator g)) = _
    rw [← r.target, hr, ← r.source, hr]
    simp
  have hbz : b * z * b⁻¹ = z := by
    have aux := conjugate_same hq hz b
    rw [one_mul, inv_one, mul_one] at aux
    have aux' : z * b = b * z := (mul_inv_eq_iff_eq_mul.mp aux)
    rw [← aux', mul_inv_cancel_right]
  let u : C(I, U) := ⟨fun t => b * r t * b⁻¹, by fun_prop⟩
  have h₀ : u 0 = 1 := by change b * r 0 * b⁻¹ = _; rw [r.source, mul_one, mul_inv_cancel]
  have h₁ : u 1 = z := by change b * r 1 * b⁻¹ = _; rw [r.target]; exact hbz
  have hu (t : I) : q (u t) = l t := by
    change q (b * r t * b⁻¹) = _
    rw [map_mul, map_mul, map_inv, hr, hb, hl]
    change a * (a⁻¹ * f (turn t) * a) * a⁻¹ = _
    group
  rw [endpointKernelEquiv_fromPath]
  have h0 : l.toContinuousMap 0 = q 1 := l.source.trans q.map_one.symm
  let j := hq.liftPath l.toContinuousMap 1 h0
  have hj : ⇑j = ⇑u := by
    apply hq.eq_of_comp_eq j.continuous u.continuous ?_ 0
    · exact (hq.liftPath_zero _ _ h0).trans h₀.symm
    · exact (hq.liftPath_lifts _ _ h0).trans (funext fun t => (hu t).symm)
  exact (congrFun hj 1).trans h₁

private theorem surface_genus_exists
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ⊤ S] (s : S) :
    ∃ g : ℕ, Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g := by
  obtain ⟨k, hk⟩ := markedComplexClass (S := S)
  obtain ⟨G, _, _, _, hG, _⟩ := hk s
  obtain ⟨_, _, f, _, _, _, _, _, hf, _⟩ := wordPolygonEquivalence k
  obtain ⟨_, _, _, e, _⟩ := edgePresentation k
  refine ⟨k, ?_⟩
  have h1 : FundamentalGroup S s ≃* FundamentalGroup (Space k .polygon) (Space.rim (PolygonFace.vertex k)) :=
    (baseHomeoEquiv G hG).symm
  have h2 : FundamentalGroup (Space k .polygon) (Space.rim (PolygonFace.vertex k)) ≃* WordGroup k :=
    ((baseHomeoEquiv f hf).symm.trans (orderCorrection (PolygonEdgePresentation.vertex k))).trans e.symm
  exact surfacePeriodRank (h1.trans h2)

/-- Lemma 3.23: Let `S` be a compact connected Riemann surface and `G` a
connected complex reductive Lie group. For any flat principal `G`-bundle `Z`
over `S`, its characteristic class `c(Z) ∈ π₁(G, 1)` exists, is uniquely
determined at every basepoint frame `v` over `s`, and is a torsion element. -/
theorem flatCharacteristicClassIsTorsion
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ⊤ S]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℂ, F) ⊤ G]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E H] [LieGroup 𝓘(ℂ, E) ⊤ H]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (i : L ≃ₗ[ℂ] E)
    (hbracket : (originChart E H).Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (Fin r → ℂ)ˣ × H →* G)
    (hq : Surjective q ∧ Continuous q ∧ IsOpenMap q ∧ Finite q.ker ∧
      (∀ y : (Fin r → ℂ)ˣ × H, q y = 1 →
        ∀ x : (Fin r → ℂ)ˣ × H, y * x = x * y) ∧
      ContDiffAt ℂ ⊤ (fun p : (Fin r → ℂ) × E =>
        chartAt F (1 : G)
          (q (complexTorusExponential p.1, (originChart E H).pt p.2))) 0)
    {ι : Type} (Z : FiberBundleCore ι S G) (flat : Flat Z)
    (principal : PrincipalChanges Z) (s : S) :
    ∃ (g : ℕ) (P : Presentation s g),
      Nonempty (Descent Z s) ∧
      Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g ∧
      ∀ v : Z.TotalSpace, Z.proj v = s →
        ∃ c : FundamentalGroup G 1,
          (∀ x, Characteristic Z v P x ↔ x = c) ∧ IsOfFinOrder c := by
  obtain ⟨g, hgenus⟩ := surface_genus_exists s
  let := NormedSpace.restrictScalars ℝ ℂ F
  let : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace F G
  have : PathConnectedSpace G :=
    pathConnectedSpace_iff_univ.mpr (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)
  obtain ⟨U, _, _, _, _, qG, hqG⟩ := chartedUniversalGroupCover F G
  obtain ⟨P, d, _⟩ := orientedSurfaceHolonomyData S g G Z flat principal s hgenus
  refine ⟨g, P, ⟨d⟩, hgenus, fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := characteristic_exists P flat principal v hv
  choose w hw using fun j : Letter g => groupCoverSurjective qG hqG (d.ρ (loop (P.α j)))
  have huniq : ∀ x, Characteristic Z v P x ↔ x = c := by
    intro x
    constructor
    · intro hx
      apply (endpointKernelEquiv qG hqG).injective
      exact Subtype.ext
        ((any_frame_endpoint d P principal hqG hv x hx w hw).trans
          (any_frame_endpoint d P principal hqG hv c hc w hw).symm)
    · rintro rfl
      exact hc
  have htors : IsOfFinOrder c :=
    relatorClassTorsion (F := F) r i hbracket hr q hq qG hqG w c
      (any_frame_endpoint d P principal hqG hv c hc w hw)
  exact ⟨c, huniq, htors⟩

end ComplexFiberBundle.Geometry.WeilCriterion
end
