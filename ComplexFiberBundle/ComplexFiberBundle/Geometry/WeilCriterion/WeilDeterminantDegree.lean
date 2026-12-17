import ComplexFiberBundle.Geometry.WeilCriterion.GoodDiscs
import ComplexFiberBundle.Geometry.WeilCriterion.CharacterComparison
import ComplexFiberBundle.Geometry.WeilCriterion.PrincipalCharacteristic

/-! The determinant degree via the positive surface clutching loop. -/
noncomputable section
open Set Function TopologicalSpace Topology ContinuousMonoidHom
open scoped Manifold
open NonlinearHodge.PaperGeometry.Weil
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching

namespace ComplexFiberBundle.Geometry.WeilCriterion.GoodDiscs

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ} (F : GoodDiscs O J)
    {s : S} {m : ℕ} (M : Presentation s m)
    (L : LineTransitionLogs (E := ℂ) O)

private theorem cont (i j : ι) : ContinuousOn (L.transition i j) (O i ∩ O j) := by
  apply Units.isEmbedding_val₀.isInducing.continuousOn_iff.mpr
  exact (Complex.continuous_exp.comp_continuousOn (L.holomorphic i j).continuousOn).congr
    (fun x hx => (L.exp_log i j x hx.1 hx.2).symm)

private theorem law (i j k : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) (hk : x ∈ O k) :
    L.transition j k x * L.transition i j x = L.transition i k x :=
  (mul_comm _ _).trans (L.cocycle i j k x hi hj hk)

/-- The nonzero frames of the actual complex line specified by its transition functions. -/
def scalarCore : FiberBundleCore ι S ℂˣ :=
  CurveCover.principalCore F.covers (cont L) (law L)

private theorem scalar_exists :
    ∃ c, Characteristic (F.scalarCore L) ⟨s,(1 : ℂˣ)⟩ M c := by
  exact principal_characteristic_exists M
    (CurveCover.principalCore_changes F.covers (cont L) (law L)) ⟨s,(1 : ℂˣ)⟩ rfl

/-- The integer winding of the positively read transition between the graph
and disk frames of a line bundle. -/
def scalarDegree : ℤ :=
  complexUnitsWindingEquiv (Additive.ofMul (F.scalar_exists M L).choose)

variable [Fintype ι] [CompactSpace S] [ConnectedSpace S] [T2Space S]

/-- The comparison holds for every clutching representative. In particular
the zero test does not depend on the choices of sections or frame. -/
theorem chernExact_iff_clutching {v : (F.scalarCore L).TotalSpace}
    {c : FundamentalGroup ℂˣ 1} (hc : Characteristic (F.scalarCore L) v M c) :
    L.ChernExact ↔ complexUnitsWindingEquiv (Additive.ofMul c) = 0 := by
  let : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let : LocallyPathConnectedSpace (Multiplicative ℂ) :=
    (inferInstance : LocallyPathConnectedSpace ℂ)
  let : LocallyPathConnectedSpace ℂˣ :=
    (complexExponentialCover_covering.isOpenMap.isQuotientMap
      complexExponentialCover_continuous complexExponentialCover_surjective).locallyPathConnectedSpace
  let χ := ContinuousMonoidHom.id ℂˣ
  have hz := CurveCover.chernExact_iff_winding F.covers (cont L) (law L) F.frames F.doubles
    complexExponentialCover complexExponentialCover_covering complexExponentialCover_surjective
    χ L (fun _ _ _ => rfl) hc
  change L.ChernExact ↔ complexUnitsWindingEquiv (Additive.ofMul
    (characterOnFundamentalGroup complexExponentialCover complexExponentialCover_covering
      complexExponentialCover_surjective χ c)) = 0 at hz
  have he : characterOnFundamentalGroup complexExponentialCover complexExponentialCover_covering
      complexExponentialCover_surjective χ c = c := by
    obtain ⟨f,_,γ,_,rfl⟩ := hc
    exact characterOnFundamentalGroup_fromPath complexExponentialCover complexExponentialCover_covering
      complexExponentialCover_surjective χ γ
  rw [he] at hz
  exact hz

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Degree of a holomorphic vector bundle, computed from the clutching class
of its determinant line in the given oriented polygon presentation. -/
def clutchingDegree (A : Remak.Bundle O V) : ℤ :=
  F.scalarDegree M (F.detLogs A)

theorem detChernZero_iff_degree (A : Remak.Bundle O V) :
    F.DetChernZero A ↔ F.clutchingDegree M A = 0 :=
  F.chernExact_iff_clutching M (F.detLogs A) (F.scalar_exists M (F.detLogs A)).choose_spec

end ComplexFiberBundle.Geometry.WeilCriterion.GoodDiscs
end
