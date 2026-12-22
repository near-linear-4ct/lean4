import Lake
open Lake DSL

set_option maxRecDepth 100000
set_option maxHeartbeats 0

package «planar-four-coloring» where
  -- Some proof files use legacy imports of module-system libraries.
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"

lean_lib GraphMinor where
  srcDir := "GraphMinor"

-- Each directory below is a Lake source root. The physical folders can be
-- organized without changing the existing Lean module names.
set_option hygiene false in
macro "proof_library " lib:identOrStr " in " dir:str : command =>
  `(lean_lib $lib where
      srcDir := $dir
      roots := #[]
      globs :=
        let modules : Array Lean.Name := run_io do
          let names ← IO.mkRef #[]
          Lean.forEachModuleInDir (__dir__ / $dir) fun name =>
            names.modify (·.push name)
          names.get
        modules.map Glob.one)

proof_library ProofLibrary000 in "Proof/Algorithm"
proof_library ProofLibrary001 in "Proof/Compatibility"
proof_library ProofLibrary018 in "Proof/Discharging/ConfigurationMatches/Class0/Part01"
proof_library ProofLibrary019 in "Proof/Discharging/ConfigurationMatches/Class0/Part02"
proof_library ProofLibrary020 in "Proof/Discharging/ConfigurationMatches/Class1"
proof_library ProofLibrary021 in "Proof/Discharging/NineAsked/Degree10/0000-0159"
proof_library ProofLibrary022 in "Proof/Discharging/NineAsked/Degree7/0000-0159"
proof_library ProofLibrary023 in "Proof/Discharging/NineAsked/Degree7/0160-0319"
proof_library ProofLibrary024 in "Proof/Discharging/NineAsked/Degree7/0320-0479"
proof_library ProofLibrary025 in "Proof/Discharging/NineAsked/Degree8/0000-0159"
proof_library ProofLibrary026 in "Proof/Discharging/NineAsked/Degree8/0160-0319"
proof_library ProofLibrary027 in "Proof/Discharging/NineAsked/Degree8/0320-0479"
proof_library ProofLibrary028 in "Proof/Discharging/NineAsked/Degree8/0480-0639"
proof_library ProofLibrary029 in "Proof/Discharging/NineAsked/Degree8/0640-0799"
proof_library ProofLibrary030 in "Proof/Discharging/NineAsked/Degree8/0800-0959"
proof_library ProofLibrary031 in "Proof/Discharging/NineAsked/Degree8/0960-1119"
proof_library ProofLibrary032 in "Proof/Discharging/NineAsked/Degree8/1120-1279"
proof_library ProofLibrary033 in "Proof/Discharging/NineAsked/Degree8/1280-1439"
proof_library ProofLibrary034 in "Proof/Discharging/NineAsked/Degree8/1440-1599"
proof_library ProofLibrary035 in "Proof/Discharging/NineAsked/Degree9/0000-0159"
proof_library ProofLibrary036 in "Proof/Discharging/NineAsks/Degree10/0000-0159"
proof_library ProofLibrary037 in "Proof/Discharging/NineAsks/Degree7/0000-0159"
proof_library ProofLibrary038 in "Proof/Discharging/NineAsks/Degree7/0160-0319"
proof_library ProofLibrary039 in "Proof/Discharging/NineAsks/Degree7/0320-0479"
proof_library ProofLibrary040 in "Proof/Discharging/NineAsks/Degree8/0000-0159"
proof_library ProofLibrary041 in "Proof/Discharging/NineAsks/Degree8/0160-0319"
proof_library ProofLibrary042 in "Proof/Discharging/NineAsks/Degree8/0320-0479"
proof_library ProofLibrary043 in "Proof/Discharging/NineAsks/Degree8/0480-0639"
proof_library ProofLibrary044 in "Proof/Discharging/NineAsks/Degree8/0640-0799"
proof_library ProofLibrary045 in "Proof/Discharging/NineAsks/Degree8/0800-0959"
proof_library ProofLibrary046 in "Proof/Discharging/NineAsks/Degree8/0960-1119"
proof_library ProofLibrary047 in "Proof/Discharging/NineAsks/Degree8/1120-1279"
proof_library ProofLibrary048 in "Proof/Discharging/NineAsks/Degree8/1280-1439"
proof_library ProofLibrary049 in "Proof/Discharging/NineAsks/Degree8/1440-1599"
proof_library ProofLibrary050 in "Proof/Discharging/NineAsks/Degree9/0000-0159"
proof_library ProofLibrary051 in "Proof/Discharging/NineTable/Degree10/0000-0159"
proof_library ProofLibrary052 in "Proof/Discharging/NineTable/Degree7/0000-0159"
proof_library ProofLibrary053 in "Proof/Discharging/NineTable/Degree7/0160-0319"
proof_library ProofLibrary054 in "Proof/Discharging/NineTable/Degree7/0320-0479"
proof_library ProofLibrary055 in "Proof/Discharging/NineTable/Degree7/0480-0639"
proof_library ProofLibrary056 in "Proof/Discharging/NineTable/Degree7/0640-0799"
proof_library ProofLibrary057 in "Proof/Discharging/NineTable/Degree8/0000-0159"
proof_library ProofLibrary058 in "Proof/Discharging/NineTable/Degree8/0160-0319"
proof_library ProofLibrary059 in "Proof/Discharging/NineTable/Degree8/0320-0479"
proof_library ProofLibrary060 in "Proof/Discharging/NineTable/Degree8/0480-0639"
proof_library ProofLibrary061 in "Proof/Discharging/NineTable/Degree9/0000-0159"
proof_library ProofLibrary062 in "Proof/Discharging/NineTable/Degree9/0160-0319"
proof_library ProofLibrary063 in "Proof/Discharging/Shared"
proof_library ProofLibrary077 in "Proof/Discharging/SingleNet/Degree7/0000-0159"
proof_library ProofLibrary078 in "Proof/Discharging/SingleNet/Degree7/0160-0319"
proof_library ProofLibrary079 in "Proof/Discharging/SingleNet/Degree7/0320-0479"
proof_library ProofLibrary080 in "Proof/Discharging/SingleNet/Degree8/0000-0159"
proof_library ProofLibrary081 in "Proof/Discharging/SingleNet/Degree8/0160-0319"
proof_library ProofLibrary082 in "Proof/Discharging/SingleNet/Degree8/0320-0479"
proof_library ProofLibrary083 in "Proof/Discharging/SingleNet/Degree8/0480-0639"
proof_library ProofLibrary084 in "Proof/Discharging/SingleNet/Degree8/0640-0799"
proof_library ProofLibrary085 in "Proof/Discharging/SingleNet/Degree8/0800-0959"
proof_library ProofLibrary086 in "Proof/Discharging/SingleNet/Degree8/0960-1119"
proof_library ProofLibrary087 in "Proof/Discharging/SingleNet/Degree8/1120-1279"
proof_library ProofLibrary088 in "Proof/Discharging/SingleNet/Degree8/1280-1439"
proof_library ProofLibrary089 in "Proof/Discharging/SingleNet/Degree8/1440-1599"
proof_library ProofLibrary090 in "Proof/Discharging/SingleTable/Degree7/8000-8159"
proof_library ProofLibrary091 in "Proof/Discharging/SingleTable/Degree8/8000-8159"
proof_library ProofLibrary092 in "Proof/Discharging/TenCert/Degree10/0000-0159"
proof_library ProofLibrary093 in "Proof/Discharging/TenCert/Degree9/0000-0159"
proof_library ProofLibrary094 in "Proof/Discharging/TenLink/Degree7/0000-0159"
proof_library ProofLibrary095 in "Proof/Discharging/TenLink/Degree8/0000-0159"
proof_library ProofLibrary096 in "Proof/Discharging/TenNet/Degree7/0000-0159"
proof_library ProofLibrary097 in "Proof/Discharging/TenNet/Degree7/0160-0319"
proof_library ProofLibrary098 in "Proof/Discharging/TenNet/Degree7/0320-0479"
proof_library ProofLibrary099 in "Proof/Discharging/TenNet/Degree8/0000-0159"
proof_library ProofLibrary100 in "Proof/Discharging/TenNet/Degree8/0160-0319"
proof_library ProofLibrary101 in "Proof/Discharging/TenNet/Degree8/0320-0479"
proof_library ProofLibrary102 in "Proof/Discharging/TenNet/Degree8/0480-0639"
proof_library ProofLibrary103 in "Proof/Discharging/TenNet/Degree8/0640-0799"
proof_library ProofLibrary104 in "Proof/Discharging/TenNet/Degree8/0800-0959"
proof_library ProofLibrary105 in "Proof/Discharging/TenNet/Degree8/0960-1119"
proof_library ProofLibrary106 in "Proof/Discharging/TenNet/Degree8/1120-1279"
proof_library ProofLibrary107 in "Proof/Discharging/TenNet/Degree8/1280-1439"
proof_library ProofLibrary108 in "Proof/Discharging/TenNet/Degree8/1440-1599"
proof_library ProofLibrary109 in "Proof/Mathematics"
proof_library ProofLibrary110 in "Proof/PlanarEmbedding"
proof_library ProofLibrary111 in "Proof/Reducibility/Batches/D0000-D0499"
proof_library ProofLibrary112 in "Proof/Reducibility/Batches/D0500-D0999"
proof_library ProofLibrary113 in "Proof/Reducibility/Batches/D1000-D1499"
proof_library ProofLibrary114 in "Proof/Reducibility/Batches/D1500-D1999"
proof_library ProofLibrary115 in "Proof/Reducibility/Batches/D2000-D2499"
proof_library ProofLibrary116 in "Proof/Reducibility/Batches/D2500-D2999"
proof_library ProofLibrary117 in "Proof/Reducibility/Batches/D3000-D3499"
proof_library ProofLibrary118 in "Proof/Reducibility/Batches/D3500-D3999"
proof_library ProofLibrary119 in "Proof/Reducibility/Batches/D4000-D4499"
proof_library ProofLibrary120 in "Proof/Reducibility/Batches/D4500-D4999"
proof_library ProofLibrary121 in "Proof/Reducibility/Batches/D5000-D5499"
proof_library ProofLibrary122 in "Proof/Reducibility/Batches/D5500-D5999"
proof_library ProofLibrary123 in "Proof/Reducibility/Batches/D6000-D6499"
proof_library ProofLibrary124 in "Proof/Reducibility/Batches/D6500-D6999"
proof_library ProofLibrary125 in "Proof/Reducibility/Batches/D7000-D7499"
proof_library ProofLibrary126 in "Proof/Reducibility/Batches/D7500-D7999"
proof_library ProofLibrary127 in "Proof/Reducibility/Batches/D8000-D8199"
proof_library Configurations in "Proof/Reducibility/Configurations"
proof_library ProofLibrary129 in "Proof/Reducibility/Shared"
proof_library ProofLibrary130 in "Proof/WordRAM/Modules01"
proof_library ProofLibrary131 in "Proof/WordRAM/Modules02"

proof_library NineTableCatalogue in "Proof/Discharging/NineTable/Catalogue"

proof_library NineTableCharts in "Proof/Discharging/NineTable/Charts"

proof_library NineTableStars in "Proof/Discharging/NineTable/Stars"

proof_library ConfigurationMatchLabels in "Proof/Discharging/ConfigurationMatches/RimLabels"
proof_library TreeCertificates in "Proof/Discharging/TreeCertificates"

@[default_target]
lean_lib Structural where
  srcDir := "Proof/Discharging"

@[default_target]
lean_lib FourColoring where
  srcDir := "Proof"

-- Construct routing candidates in Lean during elaboration.
lean_lib RoutingInputReader where
  srcDir := "Proof/Reducibility/InputReader"
  roots := #[`Load, `RoutingMasks]
  precompileModules := true
