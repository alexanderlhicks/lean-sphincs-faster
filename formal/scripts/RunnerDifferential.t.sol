// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanSphincs} from "../src/LeanSphincs.sol";

interface FileVm {
    function readFileBinary(string calldata path) external view returns (bytes memory data);
}

contract DifferentialTest {
    FileVm private constant vm = FileVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    LeanSphincs private immutable verifier = new LeanSphincs();
    error Disagreement(uint256 caseIndex);

    function testLeanCorpus() external view {
        bytes memory cases = vm.readFileBinary("cache/differential.bin");
        uint256 cursor;
        uint256 caseIndex;
        while (cursor < cases.length) {
            bytes32 seed;
            bytes32 root;
            bytes32 m0;
            bytes32 m1;
                bool expected;
            uint256 length;
            assembly ("memory-safe") {
                let ptr := add(add(cases, 32), cursor)
                seed := mload(ptr)
                root := mload(add(ptr, 32))
                m0 := mload(add(ptr, 64))
                m1 := mload(add(ptr, 96))
                expected := mload(add(ptr, 128))
                length := mload(add(ptr, 160))
            }
            cursor += 192;
            bytes memory signature = new bytes(length);
            assembly ("memory-safe") {
                mcopy(add(signature, 32), add(add(cases, 32), cursor), length)
            }
            if (verifier.verify(seed, root, m0, m1, signature) != expected) {
                revert Disagreement(caseIndex);
            }
            cursor += length;
            ++caseIndex;
        }
        require(caseIndex != 0, "missing verification cases");
    }
}
