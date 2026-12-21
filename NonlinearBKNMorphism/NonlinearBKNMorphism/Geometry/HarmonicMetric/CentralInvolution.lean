import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedIdentityRealForm

/-!
# Central involutions preserve a cscK metric

The compact real form theorem for the polarized stabilizer forces
every central involution of the identity component to preserve the
metric. This applies to the relative sign change of a split ruled
surface whenever the connected polarized automorphism group is the
diagonal torus.
-/

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Algebra.LieGroups.CentralCover

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 10

theorem compact_contains_central_involution {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} (hm : IsMaximalCompact K)
    {z : G} (hz : z*z = 1) (hc : ∀ k ∈ K, k * z = z * k) : z ∈ K := by
  have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  let U : Set G := (K : Set G) ∪ (fun k => z * k) '' (K : Set G)
  let D : Subgroup G := {
    carrier := U
    one_mem' := Or.inl K.one_mem
    mul_mem' := by
      rintro x y (hx|⟨x,hx,rfl⟩) (hy|⟨y,hy,rfl⟩)
      · exact Or.inl (K.mul_mem hx hy)
      · exact Or.inr ⟨x*y,K.mul_mem hx hy,by rw [← mul_assoc,hc x hx,mul_assoc]⟩
      · exact Or.inr ⟨x*y,K.mul_mem hx hy,(mul_assoc _ _ _).symm⟩
      · left
        rw [mul_assoc,← mul_assoc x, hc x hx,← mul_assoc z,← mul_assoc z,hz,one_mul]
        exact K.mul_mem hx hy
    inv_mem' := by
      rintro x (hx|⟨x,hx,rfl⟩)
      · exact Or.inl (K.inv_mem hx)
      · exact Or.inr ⟨x⁻¹,K.inv_mem hx,by rw [mul_inv_rev,hi,hc x⁻¹ (K.inv_mem hx)]⟩ }
  have hD : IsCompact (D : Set G) :=
    hm.1.union (hm.1.image (continuous_const.mul continuous_id))
  exact hm.2 D hD (fun _ hk => Or.inl hk)
    (show z ∈ D from Or.inr ⟨1,K.one_mem,mul_one z⟩)

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

theorem central_isometry (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r)
    (z : G.carrier) (hz : z * z = 1) (h₀ : z ∈ connectedComponent (1 : G.carrier))
    (hZ : ∀ k ∈ connectedComponent (1 : G.carrier), k * z = z * k) :
    pull (A.act z) om = om := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let T := identityManifold G
  let M := identityIntersection G (polarizedStabilizer A om)
  let Z : T.carrier := (⟨z,h₀⟩ : identitySubgroup G)
  have h : IsMaximalCompact M := (polarizedIdentityRealForm A ho hL hc).1.2.1
  have h₁ : Z * Z = 1 := Subtype.ext hz
  have h₂ : ∀ k ∈ M, k * Z = Z * k := by
    intro k _
    exact Subtype.ext (hZ k.val k.property)
  exact compact_contains_central_involution h h₁ h₂

end NonlinearBKNMorphism.Polarized.Jumping
