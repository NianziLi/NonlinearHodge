import NonlinearBKNMorphism.Geometry.Correspondence.MatrixAmbient
import NonlinearBKNMorphism.Geometry.Correspondence.TotallyReal

/-!
# Real forms at arbitrary points of a matrix subgroup

Left translation identifies real curve velocities at a subgroup point
with velocities at the identity. Since translation in the affine model
is complex linear, the identity-level span condition transports as well.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open scoped Manifold

variable (G : ReductiveGroup)

/-- Translate a curve in the coordinate image back to the identity. -/
private theorem tangent_to_one (g : G.Points) {v : Slot G.n → ℂ}
    (hv : v ∈ TotallyReal.tangent (Set.range G.coord) (G.coord g)) :
    G.Tangent Set.univ (G.ambientMul (G.coord g⁻¹) v) := by
  obtain ⟨c, hc, hmem, hd⟩ := hv
  choose p hp using hmem
  refine ⟨fun t => g⁻¹ * p t, ?_, fun _ => Set.mem_univ _, ?_⟩
  · have e := G.coord_injective ((hp 0).trans hc)
    simp [e]
  · have eq : (fun t => G.coord (g⁻¹ * p t)) = G.ambientMul (G.coord g⁻¹) ∘ c := by
      funext t
      rw [← G.ambientMul_coord, hp t]
      rfl
    rw [eq]
    exact (((G.ambientMul (G.coord g⁻¹)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt 0 hd

/-- Translate a curve in a subgroup from the identity to `g`. -/
private theorem tangent_from_one (K : Subgroup G.Points) {g : G.Points} (hg : g ∈ K)
    {v : Slot G.n → ℂ} (hv : G.Tangent (K : Set G.Points) v) :
    G.ambientMul (G.coord g) v ∈
      TotallyReal.tangent (G.coord '' (K : Set G.Points)) (G.coord g) := by
  obtain ⟨p, hp, hmem, hd⟩ := hv
  refine ⟨fun t => G.coord (g * p t), by simp [hp],
    fun t => ⟨_, K.mul_mem hg (hmem t), rfl⟩, ?_⟩
  have eq : (fun t => G.coord (g * p t)) =
      G.ambientMul (G.coord g) ∘ (fun t => G.coord (p t)) := by
    funext t
    exact (G.ambientMul_coord g (p t)).symm
  rw [eq]
  exact (((G.ambientMul (G.coord g)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt 0 hd

/-- At each point of a compact real form, its real velocities span the
velocities of the complex subgroup over the complex numbers. -/
theorem compact_tangent_span (K : Subgroup G.Points)
    (hk : G.CompactRealForm (K : Set G.Points)) {x : Slot G.n → ℂ}
    (hx : x ∈ G.coord '' (K : Set G.Points)) {v : Slot G.n → ℂ}
    (hv : v ∈ TotallyReal.tangent (Set.range G.coord) x) :
    ∃ a ∈ TotallyReal.tangent (G.coord '' (K : Set G.Points)) x,
      ∃ b ∈ TotallyReal.tangent (G.coord '' (K : Set G.Points)) x,
        v = a + Complex.I • b := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨a, b, ha, hb, he⟩ := (hk.2.1 _).mp (G.tangent_to_one g hv)
  refine ⟨_, G.tangent_from_one K hg ha, _, G.tangent_from_one K hg hb, ?_⟩
  have eq := congrArg (G.ambientMul (G.coord g)) he
  rwa [← G.ambientMul_assoc, G.ambientMul_coord, mul_inv_cancel, G.one_ambientMul, map_add,
    map_smul] at eq

universe u

/-- The subgroup preserving a tensor under the differential of the action.
No positivity or closedness of the tensor is needed. -/
def metricSubgroup (Y : ComplexManifold.{u}) (a : G.Points →* CategoryTheory.Aut Y)
    (ω : SuspendedMetric.Tensor Y) : Subgroup G.Points := by
  let f := fun g => evalAut Y (a g)
  let T (g : G.Points) (p : SuspendedMetric.Pair Y) : SuspendedMetric.Pair Y :=
    (f g p.1, SuspendedMetric.jac Y (f g) p.1 p.2.1, SuspendedMetric.jac Y (f g) p.1 p.2.2)
  have hol (g : G.Points) : MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (f g) :=
    (show ComplexManifold.HolomorphicMap Y Y from (a g).asIso.hom).holomorphic
  have h1 (p : SuspendedMetric.Pair Y) : T 1 p = p := by
    have h : f 1 = id := by unfold f; rw [map_one]; rfl
    unfold T
    rw [h, SuspendedMetric.jac_id]
    rfl
  have hm (g h : G.Points) (p : SuspendedMetric.Pair Y) : T (g * h) p = T g (T h p) := by
    have e : f (g * h) = f g ∘ f h := by unfold f; rw [map_mul]; rfl
    unfold T
    rw [e, SuspendedMetric.jac_comp Y p.1 (hol g _) (hol h _)]
    rfl
  have fix {g : G.Points} (hg : g ∈ metricStabilizer G Y a ω) (p : SuspendedMetric.Pair Y) :
      ω.eval (T g p) = ω.eval p := hg p.1 p.2.1 p.2.2
  refine { carrier := metricStabilizer G Y a ω, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }
  · intro g h hg hh y v w
    change ω.eval (T (g * h) (y, v, w)) = _
    rw [hm, fix hg, fix hh]
  · intro y v w
    change ω.eval (T 1 (y, v, w)) = _
    rw [h1]
  · intro g hg y v w
    change ω.eval (T g⁻¹ (y, v, w)) = _
    rw [← fix hg (T g⁻¹ (y, v, w)), ← hm, mul_inv_cancel, h1]

theorem metricSubgroup_coe (Y : ComplexManifold.{u}) (a : G.Points →* CategoryTheory.Aut Y)
    (ω : SuspendedMetric.Tensor Y) :
    (G.metricSubgroup Y a ω : Set G.Points) = metricStabilizer G Y a ω := rfl

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
