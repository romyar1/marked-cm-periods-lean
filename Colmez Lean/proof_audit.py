#!/usr/bin/env python3
"""Trace local proof dependencies. Run on the same imported root as the axiom check."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / "audit" / "Reachability.lean.in"
GUIDE = HERE / "audit" / "Guide.json"
PAPER = HERE.parent / "Publication drafts" / "Marked CM periods" / "colmez.tex"
UNRESTRICTED = "PeriodRatios ComponentInduction MarkedProducts".split()
DEGREE = "ChosenBottom.Stage.PrincipalFrames.Degree"
MEANS = ("YuanZhang MeanFormula MeanUpperBound GaloisMeans SumHeightFormula "
         "GeometricAverage RealAverage YuanZhangAverage").split()
RATIOS = ("CompatibleRatios CMCompatibleRatios GeometricPeriod RepresentsPeriods "
          "SatisfiesPeriodIdentities ColmezPeriod").split()
INDEPENDENT = """
marked_bound component_positive compatible_models compatible_induction completedReduction
marked_height_lower_bound component_comparison unique_measured_period markedPeriod_eq_lattices
induced_component_height induced_component_different canonicalArtinHeight_le
quadraticMeanValue_le analytic_extension signature_iff_tangentType tangentType_iff_charpoly
HasSignature.height_eq
markedPeriod_induce_normal markedPeriod_eq_tensors markedPeriod_eq_fractional
CMModel.Betti.Comparison.opposite_norm CMModel.Betti.Comparison.pair_iff CMModel.Betti.comparison_exists
Measured.tensor_denominators Measured.differential_rescaled Measured.reciprocal_rescaled
Measured.evaluation_kernel Measured.quotientLine Measured.valuation_pair
CMModel.quotient_gaps CMModel.paired_local_lines CMModel.common_denominators
CMModel.LocalLines.first_representatives CMModel.LocalLines.second_representatives
CMModel.Betti.quotient_degree quotientDegree_eq quotient_lower_bound
HasVarietySignature.realization HasVarietySignature.stable_iff Stable.integral_model
PotentialSignature.stable_iff PotentialSignature.height_eq
cmZero_topological cmZero_span rational_presentation exists_complexExtension
unique_analyticValue log_section_index integralDegree_eq CMModel.tensorCoordinate_tmul
CMModel.nonzero_tensor CMModel.tensorMetric_betti CMModel.tensor_degree CMModel.tensor_degree_eq
CMModel.tensor_lower_bound PotentialSignature.canonicalArtinHeight_le
PotentialSignature.varietyHeight_lower_bound
ChosenBottom.Stage.PrincipalFrames.uniform_moved_bound
ChosenBottom.Stage.PrincipalFrames.uniform_mean_lower
""".split()
GEOMETRIC = """
IsColmezHeight.faltings IsColmezHeight.pair IsColmezHeight.unique ComplexExtension.colmez_iff
IsColmezHeight.tensor_comparison PotentialSignature.faltings
""".split()
DIRECT_IMAGE = ["ChosenBottom.Stage.PrincipalFrames.mean_linear_of_degree"]
OTHER = GEOMETRIC + DIRECT_IMAGE + """
colmez_conjecture colmez_on_CMZero CMModel.tensor_equality
IsColmezHeight.formula IsColmezHeight.height
HasVarietySignature.colmez PotentialSignature.colmez
colmez_from_means period_formula height_formula scheme_height_formula
colmez_theorem colmez_period_theorem periodIdentities_iff SatisfiesPeriodIdentities.unique
geometricPeriod_iff_colmezPeriod ColmezPeriod.at_pair
colmez_of_yuan_zhang colmez_paper
finite_period_theorem HasSignature.colmez GeometricPeriod.approx_criteria
marked_period_formula geometricPeriod_iff GeometricPeriod.unique yuanZhang_iff
meanFormula_iff_upperBound meanFormula_iff_sumHeightFormula
""".split()
KEY = """
marked_bound component_positive compatible_models compatible_induction completedReduction
CMExponential.simultaneous_transport analytic_extension CMModel.Compatible CMModel.Betti.measured
HasSignature QuadraticSeries CMModel.Betti.Comparison.opposite_norm CMModel.Betti.comparison_exists
CMModel.Betti.Comparison.PairIdentity Measured.cotangentIdeal Measured.reciprocalIdeal
IsColmezHeight ComplexExtension CMZero cmZero_span rational_presentation
PotentialSignature HasVarietySignature Stable.integral_model
Measured.evaluation_kernel quotientDegree_eq integralDegree CMModel.tensor_degree
log_section_index CMModel.tensorCoordinate
""".split() + [DEGREE] + MEANS + RATIOS
REQUIRED = {
    "colmez_theorem": """
        YuanZhang HasSignature QuadraticSeries ColmezPeriod SatisfiesPeriodIdentities
        CMModel.Betti.Comparison.opposite_norm CMModel.Betti.comparison_exists
        CMModel.Betti.Comparison.PairIdentity Measured.cotangentIdeal Measured.reciprocalIdeal
        marked_bound compatible_induction completedReduction analytic_extension
        """.split(),
    "colmez_of_yuan_zhang": """
        YuanZhang HasSignature QuadraticSeries MeanFormula GeometricPeriod CMModel.Betti.measured
        marked_bound compatible_models compatible_induction completedReduction analytic_extension
        CMExponential.simultaneous_transport
        """.split(),
    "colmez_conjecture": """
        YuanZhang HasSignature QuadraticSeries IsColmezHeight ComplexExtension CMZero cmZero_span
        ColmezPeriod SatisfiesPeriodIdentities CMModel.Betti.Comparison.PairIdentity
        marked_bound compatible_induction completedReduction analytic_extension
        """.split(),
    "colmez_on_CMZero": ["YuanZhang", "IsColmezHeight", "CMZero", "marked_bound", "cmZero_span"],
    "PotentialSignature.colmez": ["YuanZhang", "PotentialSignature", "Stable.integral_model", "marked_bound"],
    "quotient_lower_bound": ["marked_bound", "Measured.evaluation_kernel", "quotientDegree_eq"],
    "CMModel.tensor_lower_bound": ["marked_bound", "Measured.evaluation_kernel",
        "CMModel.tensorCoordinate", "log_section_index", "CMModel.tensor_degree"],
    "CMModel.tensor_equality": ["YuanZhang", "marked_bound", "CMModel.tensor_degree"],
    DIRECT_IMAGE[0]: [DEGREE, "compatible_induction"],
    "cmZero_topological": ["rational_presentation"],
    "marked_height_lower_bound": ["marked_bound", "compatible_models", "completedReduction"],
    "component_comparison": ["CMModel.Betti.measured", "compatible_induction"],
    "finite_period_theorem": ["MeanUpperBound", "RepresentsPeriods", "CMModel.Betti.measured"],
}


def manuscript_guide(guide, locations):
    """Resolve every referenced name and check the TeX labels when the source is present."""
    if len(guide) != 45:
        raise ValueError("expected the 45 named results of the December 8 manuscript")
    numbers = {}
    if PAPER.is_file():
        source = PAPER.read_text()
        pat = r"\\begin\{(?:lemma|theorem|proposition|corollary)\}(?:\[.*?\])?\s*\\label\{([^}]+)\}"
        matches = list(re.finditer(pat, source))
        if [m[1] for m in matches] != list(guide):
            raise ValueError("guide and manuscript labels differ")
        numbers = {m[1]: source.count("\n", 0, m.start()) + 1 for m in matches}
    rows = {}
    for title, row in guide.items():
        names = row["declarations"]
        if not row["note"].strip() or not names or len(names) != len(set(names)):
            raise ValueError("incomplete or duplicate guide entry: " + title)
        if any(len(locations.get(n, [])) != 1 for n in names):
            raise ValueError(f"{title}: missing or ambiguous names: " +
                             str([n for n in names if len(locations.get(n, [])) != 1]))
        rows[title] = dict(line=numbers.get(title),
                           declarations={n: next(iter(locations[n])) for n in names})
    return rows


def summary(lines, sizes=None):
    labels, edges, modules, byname = {}, defaultdict(set), defaultdict(set), {}
    counts = Counter({m: 0 for m in (sizes or {})})
    for i, row in enumerate(lines):
        m, name, j, refs = json.loads(row)
        if j > i or (j < i and labels.get(j) != name):
            raise ValueError(f"invalid name index at {i}: {name}")
        labels[j] = name
        if name.startswith("Colmez.") and name.split(".", 1)[1] in INDEPENDENT + OTHER + KEY + UNRESTRICTED:
            if byname.setdefault(name, j) != j:
                raise ValueError(f"ambiguous name: {name}")
        # Lean may retain multiple proofs of one statement in imported modules,
        # including generated equation lemmas. Conservatively take their union.
        edges[j].update(refs)
        modules[j].add(m)
        counts[m] += 1
    if sizes is not None and dict(counts) != sizes:
        raise ValueError("reachability and axiom module counts differ")
    if set().union(*edges.values()) - labels.keys():
        raise ValueError("bad local dependency index")
    missing = set(INDEPENDENT + OTHER + KEY + UNRESTRICTED) - {n[7:] for n in byname}
    if missing:
        raise ValueError(f"missing proof audit names: {sorted(missing)}")
    guide = json.loads(GUIDE.read_text())
    wanted = {n for row in guide.values() for n in row["declarations"]}
    locations = defaultdict(set)
    for j, name in labels.items():
        if name in wanted:
            locations[name].update(modules[j])
    resolved = manuscript_guide(guide, locations)

    def check(root):
        todo = [byname["Colmez." + root]]
        seen = set()
        while todo:
            node = todo.pop()
            if node not in seen:
                seen.add(node)
                todo.extend(edges[node] - seen)
        used = {labels[n] for n in seen}
        forbidden = UNRESTRICTED + ([] if root in DIRECT_IMAGE else [DEGREE])
        if root in INDEPENDENT:
            forbidden += MEANS + RATIOS
        if root in GEOMETRIC:
            forbidden += MEANS
        for key in forbidden:
            if "Colmez." + key in used:
                raise ValueError(f"{root} depends on {key}")
        for key in REQUIRED.get(root, []):
            if "Colmez." + key not in used:
                raise ValueError(f"{root} missing {key}")
        entries = sorted((m, labels[n]) for n in seen for m in modules[n])
        return dict(local_names=len(seen), modules=len(set(m for m, _ in entries)),
                    sha256=sha256(json.dumps(entries, ensure_ascii=False).encode()).hexdigest(),
                    reached=sorted(k for k in KEY if "Colmez." + k in used),
                    guide_names=sorted(used & wanted) if root in {
                        "colmez_conjecture", "quotient_lower_bound", "marked_bound",
                        "marked_height_lower_bound", "CMModel.tensor_lower_bound", "PotentialSignature.colmez"} else None,
                    excluded=sorted(forbidden))
    return dict(total_declarations=sum(counts.values()), distinct_names=len(labels),
                modules=len(counts), namespace="Colmez",
                guide_sha256=sha256(GUIDE.read_bytes()).hexdigest(), manuscript=resolved,
                roots={r:check(r) for r in INDEPENDENT + OTHER})


def audit(lean, flags, tmp, env, top, sizes, receipt):
    """Check the exact objects in the verifier's private build directory."""
    test = Path(tmp) / "Reachability.lean"
    test.write_text(f"import {top}\n" + TEMPLATE.read_text())
    proc = sp.run([lean, *flags, test], cwd=tmp, env=env, text=True, stdout=sp.PIPE, check=True)
    report = summary(proc.stdout.splitlines(), sizes)
    report.update(receipt_sha256=sha256(Path(receipt).read_bytes()).hexdigest(),
                  script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  template_sha256=sha256(TEMPLATE.read_bytes()).hexdigest())
    out = Path(receipt).with_suffix(".paths.json")
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Traced {len(report['roots'])} proofs in {report['modules']} modules.")
